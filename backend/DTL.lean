import Lean

open Lean Meta Elab Term
open Lean.Parser.Term (matchAltExpr matchAlt matchDiscr)

namespace DTL

universe u v

inductive ProofPair (P : Prop) (Q : P → Prop) : Prop where
  | mk (first : P) (second : Q first)

def ProofPair.first {P : Prop} {Q : P → Prop} (p : ProofPair P Q) : P :=
  match p with | .mk x _ => x

def ProofPair.second {P : Prop} {Q : P → Prop} (p : ProofPair P Q) : Q p.first :=
  match p with | .mk _ y => y

inductive ProofTuple (arity : Nat) (P : Prop) : Prop where
  | mk (value : P)

def ProofTuple.value {arity : Nat} {P : Prop} (p : ProofTuple arity P) : P :=
  match p with | .mk x => x

structure DataTuple (arity : Nat) (A : Sort u) : Sort (max 1 u) where
  value : A

private def markTuple (arity : Nat) (payload : Expr) : MetaM Expr := do
  mkAppM (if ← isProp payload then ``ProofTuple else ``DataTuple) #[mkNatLit arity, payload]

private def tupleMark (type : Expr) : MetaM (Name × Expr × Expr) := do
  let ty ← whnf type
  let #[arity, payload] := ty.getAppArgs | throwError "expected a tuple type, got {type}"
  match ty.getAppFn.constName? with
  | some ``ProofTuple => return (``ProofTuple.mk, arity, payload)
  | some ``DataTuple => return (``DataTuple.mk, arity, payload)
  | _ => throwError "expected a tuple type, got {type}"

inductive ProofSum (P Q : Prop) : Prop where
  | left : P → ProofSum P Q
  | right : Q → ProofSum P Q

private def expected (type : Option Expr) : TermElabM Expr :=
  type.getDM (throwError "an expected type is required; add a type annotation or ascription")

-- Distinguish explicit DTL holes from Lean's error recovery and from one another.
private axiom admitted (site : Nat) (type : Sort u) : type

syntax (name := dtSorry) "dtSorry[" num "]" : term
@[term_elab dtSorry] def elaborateSorry : TermElab := fun stx type => do
  let `(dtSorry[ $site:num ]) := stx | throwUnsupportedSyntax
  let t ← type.getDM mkFreshTypeMVar
  return mkApp2 (mkConst ``admitted [← getLevel t]) (mkNatLit site.getNat) t

private def typed (term : Syntax) (type : Expr) : TermElabM Expr :=
  elabTermEnsuringType term (some type) (catchExPostpone := false) (implicitLambda := false)

private def attempt (action : TermElabM α) : TermElabM (Option α) := do
  let saved ← saveState
  try
    return some (← withoutErrToSorry action)
  catch _ =>
    saved.restore
    return none

syntax (name := dtProduct) "dtProduct[" ("(" ident ":" term ")"),* "]" : term

private partial def product (binders : List (Ident × Term)) : TermElabM Expr := do
  match binders with
  | [] => return Lean.mkConst ``PUnit [.succ .zero]
  | [(_name, type)] => elabType type
  | (name, type) :: rest =>
    let ty ← elabType type
    withLocalDeclD name.getId ty fun x => do
      let tail ← product rest
      let family ← mkLambdaFVars #[x] tail
      if (← isProp ty) && (← isProp tail) then
        mkAppM ``ProofPair #[ty, family]
      else
        mkAppOptM ``PSigma #[some ty, some family]

elab_rules : term
  | `(dtProduct[ $[($xs:ident : $ts:term)],* ]) => do
    if xs.isEmpty then return Lean.mkConst ``PUnit [.succ .zero]
    markTuple xs.size (← product (xs.zip ts).toList)

private def applyChecked (fn arg : Expr) : TermElabM Expr := do
  let .forallE _ domain _ _ ← whnf (← inferType fn)
    | throwError "expected a function"
  let ty ← inferType arg
  unless ← isDefEq ty domain do throwError "expected {domain}, got {ty}"
  return mkApp fn arg

private def applyAll (fn : Expr) (args : Array Expr) : TermElabM Expr :=
  args.foldlM applyChecked fn

private def tupleCtor (type : Expr) : TermElabM (Name × Array Expr) := do
  let type ← whnf type
  let name := type.getAppFn.constName?
  let ctor ← match name with
    | some ``ProofPair => pure ``ProofPair.mk
    | some ``PSigma => pure ``PSigma.mk
    | some ``PUnit => pure ``PUnit.unit
    | _ => throwError "expected a tuple type, got {type}"
  return (ctor, type.getAppArgs)

private def specialized (ctor : Name) (params : Array Expr) (result : Expr) : MetaM Expr := do
  let .const _ levels := (← whnf result).getAppFn
    | throwError "expected a nominal type, got {result}"
  return mkAppN (mkConst ctor levels) params

private partial def tupleValue (items : List Term) (type : Expr) : TermElabM Expr := do
  if items.length == 1 then
    return ← typed items[0]! type
  let (ctor, params) ← tupleCtor type
  let fn ← specialized ctor params type
  match items with
  | [] =>
    unless ctor == ``PUnit.unit do throwError "empty tuple requires unit, got {type}"
    return fn
  | x :: rest =>
    let .forallE _ domain body _ ← whnf (← inferType fn)
      | throwError "tuple arity mismatch for {type}"
    let value ← typed x domain
    let fn := mkApp fn value
    let .forallE _ domain _ _ ← whnf (body.instantiate1 value)
      | throwError "tuple arity mismatch for {type}"
    return mkApp fn (← tupleValue rest domain)

private partial def inferTuple (items : List Term) : TermElabM Expr := do
  match items with
  | [] => return Lean.mkConst ``PUnit.unit [.succ .zero]
  | [x] => elabTerm x none
  | x :: xs =>
    let e ← elabTerm x none
    let tail ← inferTuple xs
    let t ← inferType e
    let s ← inferType tail
    withLocalDeclD `component t fun binder => do
      let family ← mkLambdaFVars #[binder] s
      let ctor := if (← isProp t) && (← isProp s) then ``ProofPair.mk else ``PSigma.mk
      mkAppOptM ctor #[some t, some family, some e, some tail]

syntax (name := dtTuple) "dtTuple[" term,* "]" : term
@[term_elab dtTuple] def elaborateTuple : TermElab := fun stx ty => do
    let `(dtTuple[ $xs:term,* ]) := stx | throwUnsupportedSyntax
    if let some t := ty then
      if !(← whnf t).isMVar then
        let (ctor, arity, payload) ← tupleMark t
        unless ← isDefEq arity (mkNatLit xs.getElems.size) do
          throwError "tuple arity mismatch for {t}"
        let wrapper ← specialized ctor #[arity, payload] t
        return mkApp wrapper (← tupleValue xs.getElems.toList payload)
    let payload ← inferTuple xs.getElems.toList
    let ty ← markTuple xs.getElems.size (← inferType payload)
    let (ctor, arity, t) ← tupleMark ty
    return mkApp (← specialized ctor #[arity, t] ty) payload

syntax (name := dtUnitSyntax) "dtUnit" : term
@[term_elab dtUnitSyntax] def elaborateUnit : TermElab := fun _ type => do
  if let some t := type then
    if (← whnf t).isSort then return Lean.mkConst ``PUnit [.succ .zero]
  return Lean.mkConst ``PUnit.unit [.succ .zero]

private def tupleComponent (boxed : Expr) (part arity : Nat) : TermElabM Expr := do
  let ty ← inferType boxed
  let (ctor, count, _) ← tupleMark ty
  unless ← isDefEq count (mkNatLit arity) do throwError "tuple pattern arity mismatch"
  let proj := if ctor == ``ProofTuple.mk then ``ProofTuple.value else ``DataTuple.value
  let mut value ← mkAppM proj #[boxed]
  let mut index := part
  let mut remaining := arity
  repeat
    if remaining == 1 then return value
    let ty ← whnf (← inferType value)
    let name := ty.getAppFn.constName?
    match name with
    | some ``ProofPair =>
      if index == 0 then return ← mkAppM ``ProofPair.first #[value]
      value ← mkAppM ``ProofPair.second #[value]
    | some ``PSigma =>
      if index == 0 then return ← mkAppM ``PSigma.fst #[value]
      value ← mkAppM ``PSigma.snd #[value]
    | _ => throwError "cannot destructure {ty} as a tuple"
    index := index - 1
    remaining := remaining - 1
  throwError "invalid tuple projection"

syntax "dtPart[" term ";" num ";" num "]" : term
elab_rules : term
  | `(dtPart[ $x:term ; $i:num ; $arity:num ]) => do
    tupleComponent (← elabTerm x none) i.getNat arity.getNat

syntax "dtSum[" term ";" term "]" : term
elab_rules : term
  | `(dtSum[ $a:term ; $b:term ]) => do
    let a ← elabType a
    let b ← elabType b
    mkAppM (if (← isProp a) && (← isProp b) then ``ProofSum else ``PSum) #[a, b]

private def sumParts (t : Expr) : MetaM (Option (Name × Name × Expr × Expr)) := do
  let t ← whnf t
  let #[a, b] := t.getAppArgs | return none
  match t.getAppFn.constName? with
  | some ``ProofSum => return some (``ProofSum.left, ``ProofSum.right, a, b)
  | some ``PSum => return some (``PSum.inl, ``PSum.inr, a, b)
  | _ => return none

private structure Alternative where
  path : List (Name × Expr)
  type : Expr

private def alternatives (paths : List Alternative) : MetaM (List Alternative) := do
  let mut next := []
  for p in paths do
    if let some (left, right, a, b) ← sumParts p.type then
      next := next ++ [⟨(left, p.type) :: p.path, a⟩, ⟨(right, p.type) :: p.path, b⟩]
  return next

private def inject (value : Expr) (path : List (Name × Expr)) : TermElabM Expr :=
  path.foldlM (fun e (ctor, ty) => do
    let fn ← specialized ctor (← whnf ty).getAppArgs ty
    return mkApp fn e) value

syntax (name := choiceSyntax) "dtChoice[" term ";" term "]" : term

@[term_elab choiceSyntax] def elaborateChoice : TermElab := fun stx expectedType => do
  let `(dtChoice[ $asType:term ; $asValue:term ]) := stx | throwUnsupportedSyntax
  if let some t := expectedType then
    if (← whnf t).isSort then return ← elabTerm asType expectedType
  elabTerm asValue expectedType (implicitLambda := false)

private def userName (name : Name) : Bool :=
  (`DTLUser).isPrefixOf name

initialize proofRecords : EnvExtension (NameMap (Array Name)) ← registerEnvExtension (pure {})

syntax "dtRegisterRecord " ident " dtFields " ident* : command
elab_rules : command
  | `(dtRegisterRecord $name:ident dtFields $keys:ident*) =>
    modifyEnv fun env => proofRecords.modifyState env (·.insert name.getId (keys.map (·.getId)))

private def recordFields (env : Environment) (name : Name) : Option (Array Name) :=
  (getStructureInfo? env name).map (·.fieldNames) <|> (proofRecords.getState env).find? name

private def recordConstructor (env : Environment) (name : Name) : Name :=
  if (getStructureInfo? env name).isSome then (getStructureCtor env name).name else name ++ `mk

private partial def proofField (value recordType : Expr) (name : Name)
    (index : Nat) : TermElabM Expr := do
  let parameters := recordType.getAppArgs
  let ctor ← specialized (name ++ `mk) parameters recordType
  let ctorType ← inferType ctor
  let project ← withLocalDeclD `record recordType fun receiver => do
    forallBoundedTelescope ctorType (some index) fun earlier remainder => do
      let .forallE _ domain _ _ ← whnf remainder | throwError "invalid record field"
      let mut type := domain
      for j in [:earlier.size] do
        let x := earlier[j]!
        if type.containsFVar x.fvarId! then
          type := type.replaceFVar x (← proofField receiver recordType name j)
      mkLambdaFVars #[receiver] type
  let recFn ← applyAll (← mkConstWithFreshMVarLevels (name ++ `rec)) parameters
  let .forallE _ motiveType _ _ ← whnf (← inferType recFn)
    | throwError "invalid record recursor"
  unless ← isDefEq (← inferType project) motiveType do
    throwError "record field requires elimination into a sort forbidden for {recordType}"
  let recFn := mkApp recFn project
  let .forallE _ minorType _ _ ← whnf (← inferType recFn)
    | throwError "invalid record constructor case"
  let ctorInfo ← getConstInfoCtor (name ++ `mk)
  let minor ← forallBoundedTelescope minorType (some ctorInfo.numFields) fun xs _ => do
    let some field := xs[index]? | throwError "invalid record field"
    mkLambdaFVars xs field
  applyAll recFn #[minor, value]

private def projectField (value recordType : Expr) (name field : Name) : TermElabM Expr := do
  if let some keys := (proofRecords.getState (← getEnv)).find? name then
    let some index := keys.idxOf? field | throwError "unknown record field"
    proofField value recordType name index
  else
    mkProjection value field

private def finalBinder (n : Name) : Bool :=
  (n.getString!).startsWith "last_"

syntax (name := lambdaSyntax) "dtLambda[" num ";" num ";" term "]" : term

private partial def implicitSize (ty : Expr) : MetaM Nat := do
  let .forallE n domain body bi ← whnf ty | return 0
  unless bi.isImplicit || bi.isStrictImplicit do return 0
  if finalBinder n then return 1
  withLocalDecl n bi domain fun x => do
    return 1 + (← implicitSize (body.instantiate1 x))

@[term_elab lambdaSyntax] def elaborateLambda : TermElab := fun stx type => do
  let `(dtLambda[ $group:num ; $required:num ; $term:term ]) := stx | throwUnsupportedSyntax
  if let some t := type then
    let reduced ← whnf t
    if !reduced.isMVar && (← implicitSize reduced) != group.getNat then
      throwError "lambda binders do not match the expected input group"
    if required.getNat == 1 && !reduced.isForall then
      throwError "an unannotated lambda requires an expected function type"
  else if required.getNat == 1 then
    throwError "an unannotated lambda requires an expected function type"
  elabTermEnsuringType term type (implicitLambda := false)

syntax (name := callSyntax) "dtCall[" term ";" term "]" : term

@[term_elab callSyntax] def elaborateCall : TermElab := fun stx type => do
  let `(dtCall[ $f:term ; $arg:term ]) := stx | throwUnsupportedSyntax
  let mut fn ← elabTerm (← `(@$f)) none (implicitLambda := false)
  repeat
    let .forallE _ domain out bi ← whnf (← inferType fn)
      | throwError "application requires a function"
    if bi.isExplicit then
      if let some expectedType := type then
        let saved ← saveState
        let input ← mkFreshExprMVar (some domain)
        unless ← isDefEq (out.instantiate1 input) expectedType do saved.restore
      let input ← typed arg domain
      return mkApp fn input
    unless bi.isImplicit || bi.isStrictImplicit do throwError "unsupported function binder"
    fn := mkApp fn (← mkFreshExprMVar (some domain))
  throwError "could not elaborate the application"

syntax "dtLevels[" ident ";" level,* "]" : term
elab_rules : term
  | `(dtLevels[ $id:ident ; $levels:level,* ]) => do
    let e ← elabTerm (← `(@$id:ident)) none
    let .const name _ := e | throwError "universe arguments require a declaration name"
    let info ← getConstInfo name
    unless levels.getElems.size == info.levelParams.length do
      throwError "supply all {info.levelParams.length} universe arguments"
    return Lean.mkConst name (← levels.getElems.toList.mapM fun level => elabLevel level.raw)

syntax "dtImplicit[" term ";" term,* "]" : term
elab_rules : term
  | `(dtImplicit[ $f:term ; $args:term,* ]) => do
    let mut fn ← elabTerm (← `(@$f)) none (implicitLambda := false)
    let mut done := false
    for arg in args.getElems do
      if done then throwError "too many arguments for this implicit group"
      let .forallE n domain _ bi ← whnf (← inferType fn)
        | throwError "expected an implicit function"
      unless bi.isImplicit || bi.isStrictImplicit do throwError "expected an implicit function"
      let value ← typed arg domain
      fn := mkApp fn value
      done := finalBinder n
    unless done do throwError "supply the entire implicit group"
    return fn

private partial def showLevel : Level → String
  | .zero => "0"
  | .succ x => match x.toNat with
    | some n => toString (n + 1)
    | none => "succ(" ++ showLevel x ++ ")"
  | .param n => toString n
  | .max a b => "max(" ++ showLevel a ++ ", " ++ showLevel b ++ ")"
  | .imax a b => "imax(" ++ showLevel a ++ ", " ++ showLevel b ++ ")"
  | .mvar _ => "?"

private def showName (n : Name) : String := toString n.eraseMacroScopes

private partial def foldPair (xs : Array Expr) (idx : Nat) : MetaM Expr := do
  let domain ← inferType xs[idx]!
  if idx + 1 == xs.size then return domain
  let tail ← foldPair xs (idx + 1)
  let family ← mkLambdaFVars #[xs[idx]!] tail
  if (← isProp domain) && (← isProp tail) then
    mkAppM ``ProofPair #[domain, family]
  else
    mkAppOptM ``PSigma #[some domain, some family]

private partial def foldValues (xs : Array Expr) (idx : Nat) : TermElabM Expr := do
  if idx + 1 == xs.size then return xs[idx]!
  let ty ← foldPair xs idx
  let (ctor, args) ← tupleCtor ty
  let mk ← specialized ctor args ty
  let tail ← foldValues xs (idx + 1)
  return mkAppN mk #[xs[idx]!, tail]

private def pack (xs : Array Expr) : TermElabM (Expr × Expr) := do
  let pair ← foldPair xs 0
  let box ← markTuple xs.size pair
  let (ctor, arity, payload) ← tupleMark box
  let wrapper ← specialized ctor #[arity, payload] box
  return (box, mkApp wrapper (← foldValues xs 0))

private def applyMotive (term : Term) (args : Array Expr) (sort : Expr) : TermElabM Expr := do
  let (box, value) ← pack args
  let fnType ← withLocalDeclD `input box fun input => mkForallFVars #[input] sort
  return mkApp (← typed term fnType) value

private partial def render (e : Expr) (prec : Nat := 0) (depth : Nat := 160) : MetaM String := do
  if depth == 0 then return "…"
  let fuel := depth - 1
  let e := (← instantiateMVars e).headBeta
  match e with
  | .sort .zero => return "Prop"
  | .sort (.succ .zero) => return "Type"
  | .sort (.succ u) => return "Type<" ++ showLevel u ++ ">"
  | .sort u => return "Sort<" ++ showLevel u ++ ">"
  | .fvar id => return showName (← id.getDecl).userName
  | .mvar _ => return "?"
  | .const n _ =>
    if n == ``PUnit || n == ``PUnit.unit then return "()"
    if userName n then
      if let some (.ctorInfo _) := (← getEnv).find? n then return "." ++ n.getString!
      return showName n
    return "…"
  | .forallE n domain body bi =>
    let text ← if bi.isImplicit || bi.isStrictImplicit then
      withLocalDecl n bi domain fun x => do
        group x n (← render domain 0 fuel) (body.instantiate1 x) fuel
    else if body.hasLooseBVar 0 then
      explicit n domain body fuel
    else do
      let input ← render domain 0 fuel
      let head := domain.getAppFn
      let tuple := head.isConstOf ``ProofTuple || head.isConstOf ``DataTuple || head.isConstOf ``PUnit
      let input := if tuple then input else "(" ++ input ++ ")"
      return input ++ " " ++ (← render body 0 fuel)
    return if prec == 0 then text else "{" ++ text ++ "}"
  | .lam n domain body _ =>
    let text ← explicit n domain body fuel
    return if prec == 0 then text else "{" ++ text ++ "}"
  | .letE _ _ v body _ => render (body.instantiate1 v) prec fuel
  | .mdata _ e => render e prec fuel
  | .app .. =>
    let head := e.getAppFn
    let args := e.getAppArgs
    if head.isConstOf ``admitted && args.size >= 2 then
      return ← renderApp "sorry" (mkAppN head (args.extract 0 2)) (args.extract 2 args.size) fuel
    if [``ProofTuple.value, ``DataTuple.value, ``ProofPair.first, ``ProofPair.second,
        ``PSigma.fst, ``PSigma.snd].any head.isConstOf then
      let reduced ← whnf e
      if reduced != e then return ← render reduced prec fuel
      return "…"
    if head.isConstOf ``ProofSum || head.isConstOf ``PSum then
      let left ← render args[0]! 1 fuel
      let right ← render args[1]! 2 fuel
      let text := left ++ " | " ++ right
      return if prec <= 1 then text else "{" ++ text ++ "}"
    if head.isConstOf ``ProofTuple || head.isConstOf ``DataTuple then
      let count := (← getNatValue? args[0]!).getD 1
      let parts ← renderTuple args[1]! count fuel
      return "(" ++ String.intercalate ", " parts ++ ")"
    if head.isConstOf ``Quot then
      let carrier ← render args[0]! 0 fuel
      let relation ← render args[1]! 0 fuel
      return "quotient(" ++ carrier ++ ", " ++ relation ++ ")"
    if head.isConstOf ``Quot.mk then
      return ".intro(" ++ (← render args[2]! 0 fuel) ++ ")"
    if head.isConstOf ``ProofTuple.mk || head.isConstOf ``DataTuple.mk then
      let count := (← getNatValue? args[0]!).getD 1
      let parts ← renderValues args[2]! count fuel
      return "(" ++ String.intercalate ", " parts ++ ")"
    if let some name := head.constName? then
      if userName name then
        if let some (.ctorInfo ci) := (← getEnv).find? name then
          let args ← (args.extract ci.numParams args.size).mapM fun a => render a 0 fuel
          let tag := "." ++ name.getString!
          return if args.isEmpty then tag else tag ++ "(" ++ String.intercalate ", " args.toList ++ ")"
        if let some projection := (← getEnv).getProjectionFnInfo? name then
          if let some receiver := args[projection.numParams]? then
            let shownReceiver ← render receiver 3 fuel
            let rest := args.extract (projection.numParams + 1) args.size
            return ← renderApp (shownReceiver ++ "." ++ name.getString!) receiver rest fuel false
    let name ← render head 3 fuel
    renderApp name head args fuel
  | .proj n i v =>
    if let some f := (getStructureInfo? (← getEnv) n).bind (fun info => info.fieldNames[i]?) then
      return (← render v 3 fuel) ++ "." ++ f.getString!
    return "…"
  | _ => return "…"
where
  explicit (name : Name) (domain body : Expr) (fuel : Nat) : MetaM String := do
    let head := domain.getAppFn
    if head.isConstOf ``PUnit then
      return "() " ++ (← render (body.instantiate1 (mkConst ``PUnit.unit [.succ .zero])) 0 fuel)
    if head.isConstOf ``ProofTuple || head.isConstOf ``DataTuple then
      let (ctor, arity, payload) ← tupleMark domain
      let count := (← getNatValue? arity).getD 1
      let constructor ← specialized ctor #[arity, payload] domain
      return ← explicitInputs name payload count #[] constructor body fuel
    withLocalDeclD name domain fun x => do
      let rhs ← render (body.instantiate1 x) 0 fuel
      return "(" ++ showName name ++ ": " ++ (← render domain 0 fuel) ++ ") " ++ rhs

  explicitInputs (name : Name) (payload : Expr) (count : Nat) (parts : Array String)
      (wrap body : Expr) (fuel : Nat) : MetaM String := do
    if count <= 1 then
      return ← withLocalDeclD name payload fun x => do
        let input := showName name ++ ": " ++ (← render payload 0 fuel)
        let rhs ← render (body.instantiate1 (mkApp wrap x).headBeta) 0 fuel
        return "(" ++ String.intercalate ", " (parts.push input).toList ++ ") " ++ rhs
    let payload ← whnf payload
    let #[first, tail] := payload.getAppArgs | return "…"
    let ctor := if payload.getAppFn.isConstOf ``ProofPair then ``ProofPair.mk else ``PSigma.mk
    let name := if tail.isLambda && tail.bindingName! != `component then tail.bindingName!
                else Name.mkSimple s!"arg{parts.size + 1}"
    withLocalDeclD name first fun x => do
      let input := showName name ++ ": " ++ (← render first 0 fuel)
      let constructor ← specialized ctor #[first, tail] payload
      let next ← withLocalDeclD `tail (mkApp tail x).headBeta fun t =>
        mkLambdaFVars #[t] (mkApp wrap (mkAppN constructor #[x, t]))
      explicitInputs (Name.mkSimple s!"arg{parts.size + 2}") (mkApp tail x).headBeta
        (count - 1) (parts.push input) next body fuel

  group (x : Expr) (name : Name) (domain : String) (body : Expr) (fuel : Nat) : MetaM String := do
    let _ := x
    let piece := showName name ++ ": " ++ domain
    let pieces ← moreGroup #[piece] name body fuel
    return "<" ++ String.intercalate ", " pieces.1.toList ++ "> " ++ pieces.2

  moreGroup (pieces : Array String) (name : Name) (body : Expr)
      (fuel : Nat) : MetaM (Array String × String) := do
    if fuel == 0 then return (pieces, "…")
    if !finalBinder name then
      if let .forallE n d b bi := body then
        if bi.isImplicit || bi.isStrictImplicit then
          let text ← render d 0 fuel
          return ← withLocalDecl n bi d fun y =>
            moreGroup (pieces.push (showName n ++ ": " ++ text)) n (b.instantiate1 y) (fuel - 1)
    return (pieces, ← render body 0 fuel)

  renderApp (text : String) (fn : Expr) (args : Array Expr) (fuel : Nat)
      (inferBinder : Bool := true) : MetaM String := do
    let mut expr := fn
    let mut out := text
    let mut group := #[]
    for arg in args do
      let shown ← render arg 0 fuel
      let ty ← if inferBinder then whnf (← inferType expr) else pure (.sort .zero)
      if let .forallE n _ _ bi := ty then
        if bi.isImplicit || bi.isStrictImplicit then
          group := group.push shown
          if finalBinder n then
            out := out ++ "<" ++ String.intercalate ", " group.toList ++ ">"
            group := #[]
        else
          if !group.isEmpty then
            out := out ++ "<" ++ String.intercalate ", " group.toList ++ ">"
            group := #[]
          let head := arg.getAppFn
          if head.isConstOf ``ProofTuple.mk || head.isConstOf ``DataTuple.mk || head.isConstOf ``PUnit.unit then
            out := out ++ shown
          else
            out := out ++ "(" ++ shown ++ ")"
      else
        out := out ++ "(" ++ shown ++ ")"
      expr := mkApp expr arg
    if !group.isEmpty then
      out := out ++ "<" ++ String.intercalate ", " group.toList ++ ">"
    return out

  renderTuple (ty : Expr) (count fuel : Nat) : MetaM (List String) := do
    if count <= 1 then return [← render ty 0 fuel]
    let #[first, tail] := ty.getAppArgs | return [← render ty 0 fuel]
    let a ← render first 0 fuel
    let tail ← instantiateMVars tail
    if let .lam n d b _ := tail then
      let first := if b.hasLooseBVar 0 then showName n ++ ": " ++ a else a
      return first :: (← withLocalDeclD n d fun x => renderTuple (b.instantiate1 x) (count - 1) fuel)
    return [a, ← render tail 0 fuel]

  renderValues (value : Expr) (count fuel : Nat) : MetaM (List String) := do
    if count <= 1 then return [← render value 0 fuel]
    let #[_, _, first, tail] := value.getAppArgs | return [← render value 0 fuel]
    return (← render first 0 fuel) :: (← renderValues tail (count - 1) fuel)

syntax (name := dtCheck) "dtCheck[" term "]" : term
@[term_elab dtCheck] def elaborateCheck : TermElab := fun stx ty => do
    let `(dtCheck[ $x:term ]) := stx | throwUnsupportedSyntax
    let some t := ty | return ← elabTerm (← `(@$x)) none
    let reduced ← whnf t
    if reduced.isMVar then
      return ← typed (← `(@$x)) t
    if let .forallE _ _ _ bi := reduced then
      if bi.isImplicit || bi.isStrictImplicit then
        return ← typed (← `(@$x)) t
    if (← sumParts t).isNone then return ← typed x t
    if let some e ← attempt (typed x t) then return e
    let mut candidates ← alternatives [⟨[], t⟩]
    while !candidates.isEmpty do
      let mut successes := []
      for p in candidates do
        let state ← saveState
        if (← attempt (typed x p.type)).isSome then
          successes := successes ++ [p]
        state.restore
      if let first :: rest := successes then
        for other in rest do
          let sameNode ← match first.path, other.path with
            | (_, a) :: as, (_, b) :: bs =>
              pure (as == bs && a == b && (← isProp a))
            | _, _ => pure false
          unless sameNode && (← isDefEq first.type other.type) do
            let a ← render first.type
            let b ← render other.type
            let pathName (p : Alternative) : String :=
              String.intercalate " then " (p.path.reverse.map fun (ctor, _) =>
                if ctor == ``ProofSum.left || ctor == ``PSum.inl then "first" else "second")
            throwError "ambiguous sum injection: {a} at {pathName first} and {b} at {pathName other} both fit"
        return ← inject (← typed x first.type) first.path
      candidates ← alternatives candidates
    throwError "no alternative of {← render t} matches this expression"

register_option dtl.editor : Bool := {
  defValue := false
  descr := "emit source-span type information for the DTL language server"
}

private def memberInfo (type : Expr) : MetaM (Array (String × String)) := do
  let ty ← whnf type
  let some head := ty.getAppFn.constName? | return #[]
  if head == ``Quot then return #[("m_696e74726f", "constructor")]
  unless userName head do return #[]
  if let some keys := recordFields (← getEnv) head then
    return keys.map fun n => (n.getString!, "field")
  if let some (.inductInfo info) := (← getEnv).find? head then
    return info.ctors.toArray.map fun n => (n.getString!, "constructor")
  return #[]

private def observe (span : Syntax) (start stop : Nat) (type : Expr)
    (want : Option Expr := none) (target : Option Name := none) : TermElabM Unit := do
  if !dtl.editor.get (← getOptions) then return
  let payload := Json.mkObj [
    ("start", toJson start), ("end", toJson stop), ("type", toJson (← render type)),
    ("expected", toJson (← want.mapM fun w => render w)),
    ("members", toJson (← memberInfo (want.getD type))),
    ("symbol", toJson (target.map showName))]
  logInfoAt span ("DTLSITE:" ++ payload.compress)

syntax (name := observeSyntax) "dtObserve[" num ";" num ";" term "]" : term
@[term_elab observeSyntax] def elaborateObservation : TermElab := fun stx type => do
  let `(dtObserve[ $start:num ; $stop:num ; $term:term ]) := stx | throwUnsupportedSyntax
  let e ← elabTermEnsuringType term type (implicitLambda := false)
  observe stx start.getNat stop.getNat (← inferType e) type
  return e

syntax (name := dtProjection) "dtProjection[" term ";" ident ";" num ";" num "]" : term
elab_rules : term
  | `(dtProjection[ $value:term ; $field:ident ; $start:num ; $stop:num ]) => do
    let e ← elabTerm value none
    let ty ← whnf (← inferType e)
    let some n := ty.getAppFn.constName? | throwError "expected a record, got {ty}"
    if let some keys := recordFields (← getEnv) n then
      if userName n && keys.contains field.getId then
        let value ← projectField e ty n field.getId
        observe field start.getNat stop.getNat (← inferType value) (some ty) (some (n ++ field.getId))
        return value
    observe field start.getNat stop.getNat ty (some ty)
    throwError "no such field on {ty}"

syntax (name := bindingsSyntax) "dtBindings[" ("(" ident "," num "," num ")"),* ";" term "]" : term
@[term_elab bindingsSyntax] def elaborateBindings : TermElab := fun stx type => do
  let `(dtBindings[ $[($ids:ident, $starts:num, $stops:num)],* ; $body:term ]) := stx
    | throwUnsupportedSyntax
  for ((id, start), stop) in (ids.zip starts).zip stops do
    if let some (e, _) ← resolveLocalName id.getId then
      observe id start.getNat stop.getNat (← inferType e)
  elabTermEnsuringType body type (implicitLambda := false)

declare_syntax_cat dtField
syntax ident num num ":=" term : dtField
syntax (name := recordSyntax) "dtRecord[" num ";" num ";" dtField,* "]" : term

@[term_elab recordSyntax] def elaborateRecord : TermElab := fun stx type => do
  let `(dtRecord[ $start:num ; $stop:num ; $fields:dtField,* ]) := stx
    | throwUnsupportedSyntax
  let t ← expected type
  let r ← whnf t
  let some name := r.getAppFn.constName? | throwError "record literal needs a known expected structure"
  let env ← getEnv
  let some keys := recordFields env name | throwError "expected a structure, got {t}"
  unless userName name do throwError "expected a source structure, got {t}"
  observe stx start.getNat stop.getNat t type
  let mut contents : NameMap (Ident × TSyntax `num × TSyntax `num × Term) := {}
  for field in fields.getElems do
    let `(dtField| $id:ident $a:num $b:num := $term:term) := field | throwUnsupportedSyntax
    unless keys.contains id.getId do throwErrorAt id "no such record field"
    contents := contents.insert id.getId (id, a, b, term)
  let mut value ← specialized (recordConstructor env name) r.getAppArgs r
  for key in keys do
    let some (id, a, b, term) := contents.find? key | throwError "missing record fields"
    let .forallE _ required _ _ ← whnf (← inferType value)
      | throwError "invalid record constructor signature"
    observe id a.getNat b.getNat required (some t) (some (name ++ key))
    value := mkApp value (← typed term required)
  return value

syntax (name := audit) "dtAudit " ident ("allow" ident*)? : command

elab_rules : command
  | `(dtAudit $id:ident $[allow $allowed:ident*]?) => do
    let name := id.getId
    let ax ← Lean.collectAxioms name
    let permitted := (allowed.getD #[]).map (·.getId)
    let mut deps := #[]
    for a in ax do
      if a == ``Quot then continue
      if a == ``admitted then
        deps := deps.push "sorry"
        continue
      unless permitted.contains a do throwError "unexpected backend axiom {a} in {name}"
      deps := deps.push (toString a)
    let info ← getConstInfo name
    let type ← Command.liftTermElabM do render info.type
    let payload := Json.mkObj [
      ("name", toJson (toString name)), ("type", toJson type), ("axioms", toJson deps)]
    -- Keep audit results in the command snapshot when editing incrementally.
    if dtl.editor.get (← getOptions) then
      logInfo ("DTL:" ++ payload.compress)
    else
      Command.liftIO <| IO.println ("DTL:" ++ payload.compress)



syntax (name := emptySyntax) "dtEmpty[" num ";" num "]" : term

@[term_elab emptySyntax] def elaborateEmpty : TermElab := fun stx type => do
  let `(dtEmpty[ $start:num ; $stop:num ]) := stx | throwUnsupportedSyntax
  if let some t := type then
    let r ← whnf t
    if let some n := r.getAppFn.constName? then
      if userName n && (recordFields (← getEnv) n).isSome then
        observe stx start.getNat stop.getNat t type
        let x ← specialized (recordConstructor (← getEnv) n) r.getAppArgs r
        let ty ← inferType x
        if ← isDefEq ty t then return x
        throwError "record literal is missing fields"
  throwError "empty braces require a record type. Use '{ () }' for a block returning unit."

syntax (name := ctorSyntax) "dtCtor[" ident ";" num ";" num ";" term,* "]" : term

@[term_elab ctorSyntax] def elaborateConstructor : TermElab := fun stx type => do
  let `(dtCtor[ $tag:ident ; $start:num ; $stop:num ; $args:term,* ]) := stx | throwUnsupportedSyntax
  let t ← expected type
  let r ← whnf t
  let some name := r.getAppFn.constName?
    | throwError "cannot resolve constructor at expected type {t}"
  let (ctor, paramCount, fieldCount) ← if name == ``Quot && tag.getId == `m_696e74726f then
    pure (``Quot.mk, 2, 1)
  else do
    unless userName name do throwError "cannot use a contextual constructor at {t}"
    let info ← getConstInfoInduct name
    let ctor := name ++ tag.getId
    unless info.ctors.contains ctor do
      observe tag start.getNat stop.getNat t (some t)
      throwError "unknown constructor for {t}"
    let ctorInfo ← getConstInfoCtor ctor
    pure (ctor, info.numParams, ctorInfo.numFields)
  let original ← specialized ctor (r.getAppArgs.extract 0 paramCount) r
  let fnType ← inferType original
  observe tag start.getNat stop.getNat fnType (some t) (some ctor)
  let mut fn := original
  if let #[single] := args.getElems then
    if fieldCount > 1 then
      let domain ← forallBoundedTelescope fnType (some fieldCount) fun fields _ => do
        markTuple fieldCount (← foldPair fields 0)
      let value ← typed single domain
      for index in [:fieldCount] do
        fn ← applyChecked fn (← tupleComponent value index fieldCount)
    else
      let .forallE _ domain _ _ ← whnf (← inferType fn)
        | throwError "too many constructor arguments for {t}"
      fn := mkApp fn (← typed single domain)
  else
    for arg in args.getElems do
      let .forallE _ domain _ _ ← whnf (← inferType fn)
        | throwError "too many constructor arguments for {t}"
      fn := mkApp fn (← typed arg domain)
  let actual ← inferType fn
  unless ← isDefEq actual t do
    throwError "constructor has type {actual}, expected {t}"
  return fn

syntax "dtCtorPattern[" ident ";" num ";" num ";" term,* "]" : term
syntax "dtTypedPattern[" term ";" term "]" : term
syntax "dtTuplePattern[" term,* "]" : term
syntax "dtRecordPattern[" dtField,* "]" : term
declare_syntax_cat dtArm
declare_syntax_cat dtAux
syntax "|" term ("with" "(" term,* ")")? "=>" term : dtArm
syntax "respect" "(" ident,* ")" "=>" term : dtArm
syntax "and" term "motive" "(" term ")" "{" dtArm* "}" : dtAux
syntax (name := matchSyntax) "dtMatch[" term ("motive" "(" term ")")? dtArm* dtAux* "]" : term

private partial def flattenPattern (pat : Term) (ty : Expr) : TermElabM (Array Term) := do
  if pat.raw.isIdent || pat.raw.getKind == ``Lean.Parser.Term.hole then return #[pat]
  let some (left, right, a, b) ← sumParts ty | return ← flattenPayloadPattern pat ty
  let annotation : Option (Term × Expr) ←
    if let `(dtTypedPattern[ $p:term ; $t:term ]) := pat then
      pure (some (p, ← elabType t))
    else
      pure none
  let mut out := #[]
  for (ctor, domain) in [(left, a), (right, b)] do
    let patterns ← if let some (p, t) := annotation then
      if ← isDefEq domain t then flattenPattern p domain else pure #[]
    else do
      -- Check the payload directly so a structural pattern selects a direct alternative.
      pure ((← attempt (flattenPayloadPattern pat domain)).getD #[])
    for sub in patterns do
      out := out.push (← `($(mkIdent ctor):ident $sub))
  if out.isEmpty then
    if let some (_, t) := annotation then
      throwError "typed pattern {t} matches no direct sum alternative of {ty}"
    throwError "pattern matches no direct sum alternative of {← render ty}"
  return out
where
  flattenPayloadPattern (pat : Term) (ty : Expr) : TermElabM (Array Term) := do
    match pat with
    | `(dtTypedPattern[ $p:term ; $t:term ]) =>
      let t ← elabType t
      unless ← isDefEq t ty do
        throwError "pattern has type {t}, expected {ty}"
      flattenPattern p ty
    | `(dtTuplePattern[ $ps:term,* ]) =>
      if ps.getElems.isEmpty then
        unless (← whnf ty).getAppFn.isConstOf ``PUnit do throwError "unit pattern requires unit"
        return #[← `(PUnit.unit)]
      let (ctor, arity, payload) ← tupleMark ty
      unless ← isDefEq arity (mkNatLit ps.getElems.size) do throwError "tuple pattern arity mismatch"
      let c := mkIdent ctor
      (← tuplePatterns ps.getElems.toList payload).mapM fun p => `($c:ident $p)
    | `(dtCtorPattern[ $tag:ident ; $start:num ; $stop:num ; $ps:term,* ]) =>
      let ty ← whnf ty
      let some family := ty.getAppFn.constName? | throwError "constructor pattern needs an inductive type"
      let info ← getConstInfoInduct family
      let name := family ++ tag.getId
      unless userName family && info.ctors.contains name do throwError "unknown constructor for {ty}"
      let ctor ← getConstInfoCtor name
      unless ps.getElems.size == ctor.numFields do throwError "constructor pattern has wrong payload arity"
      let applied ← specialized name (ty.getAppArgs.extract 0 info.numParams) ty
      let types ← inferType applied
      observe tag start.getNat stop.getNat types (some ty) (some name)
      ctorPatterns (mkIdent name) ps.getElems.toList types #[]
    | `(dtRecordPattern[ $parts:dtField,* ]) =>
      let ty ← whnf ty
      let some name := ty.getAppFn.constName? | throwError "record pattern needs a structure"
      let env ← getEnv
      let some keys := recordFields env name | throwError "expected a record pattern for {ty}"
      let ctor := recordConstructor env name
      let mut data : NameMap Term := {}
      for part in parts.getElems do
        let `(dtField| $id:ident $_:num $_:num := $pattern:term) := part | throwUnsupportedSyntax
        unless keys.contains id.getId do throwErrorAt id "no such record field"
        if (data.find? id.getId).isSome then throwErrorAt id "duplicate record pattern field"
        data := data.insert id.getId pattern
      let fields ← keys.mapM fun key => do
        if let some pattern := data.find? key then return pattern
        `(_)
      let applied ← specialized ctor ty.getAppArgs ty
      ctorPatterns (mkIdent ctor) fields.toList (← inferType applied) #[]
    | _ => return #[pat]

  ctorPatterns (ctor : Ident) (ps : List Term) (ty : Expr)
      (args : Array Term) : TermElabM (Array Term) := do
    match ps with
    | [] =>
      if args.isEmpty then return #[⟨ctor.raw⟩]
      return #[← `($ctor:ident $args*)]
    | p :: rest =>
      let .forallE _ domain tail _ ← whnf ty | throwError "invalid constructor payload pattern"
      let mut patterns := #[]
      for h in ← flattenPattern p domain do
        let id ← if h.raw.isIdent then pure h.raw.getId else mkFreshUserName `payload
        let more ← withLocalDeclD id domain fun x =>
          ctorPatterns ctor rest (tail.instantiate1 x) (args.push h)
        patterns := patterns ++ more
      return patterns

  tuplePatterns (ps : List Term) (ty : Expr) : TermElabM (Array Term) := do
    if ps.length == 1 then return ← flattenPattern ps[0]! ty
    let (ctor, params) ← tupleCtor ty
    let c := mkIdent ctor
    let fn ← specialized ctor params ty
    match ps with
    | [] =>
      unless ctor == ``PUnit.unit do throwError "unit pattern requires unit"
      return #[← `($c:ident)]
    | p :: rest =>
      let .forallE _ domain body _ ← whnf (← inferType fn) | throwError "invalid tuple pattern"
      let heads ← flattenPattern p domain
      let mut out := #[]
      for h in heads do
        let id ← if h.raw.isIdent then pure h.raw.getId else mkFreshUserName `component
        let tails ← withLocalDeclD id domain fun x => do
          let .forallE _ tail _ _ ← whnf (body.instantiate1 x) | throwError "tuple arity mismatch"
          tuplePatterns rest tail
        for t in tails do out := out.push (← `($c:ident $h $t))
      return out

private structure CaseArm where
  pattern : Term
  hypotheses : Option (Array Term)
  body : Term
  ref : Syntax
  deriving Inhabited

private def parseArm (arm : TSyntax `dtArm) : TermElabM CaseArm := do
  let `(dtArm| | $pat:term $[with ($hs:term,*)]? => $body:term) := arm
    | throwErrorAt arm "respect is allowed only on computational quotient matches"
  return ⟨pat, hs.map (·.getElems), body, arm.raw⟩

private structure CaseSet where
  family : Expr
  mot : Option Term
  cases : Array CaseArm
  deriving Inhabited

private def elaborateMotive (motiveType : Expr) (mot : Option Term)
    (actuals : Array Expr) (result : Option Expr) : TermElabM Expr := do
  forallTelescopeReducing motiveType fun args sort => do
    let body ← match mot with
      | some m =>
        applyMotive m args sort
      | none =>
        let t ← expected result
        let mut components := #[]
        for i in [:actuals.size - 1] do
          if let some (_, arity, _) ← attempt (tupleMark (← inferType actuals[i]!)) then
            let count := (← getNatValue? arity).getD 0
            for j in [:count] do
              let old ← whnf (← tupleComponent actuals[i]! j count)
              let fresh ← tupleComponent args[i]! j count
              components := components.push (old, fresh)
        let replaced := t.replace fun x =>
          match actuals.idxOf? x with
          | some i => args[i]?
          | none => (components.find? (·.1 == x)).map (·.2)
        unless ← isDefEq (← inferType replaced) sort do
          throwError "the recursor does not permit elimination into {t}"
        pure replaced
    mkLambdaFVars args body

private def properFamily (t : Expr) : MetaM Expr := do
  let t ← whnf t
  let some name := t.getAppFn.constName? | return t
  let some (.inductInfo ind) := (← getEnv).find? name | return t
  return mkAppN t.getAppFn (t.getAppArgs.extract 0 ind.numParams)

private def motiveFamily (ty : Expr) : MetaM Expr :=
  forallTelescopeReducing ty fun xs _ => do
    if xs.isEmpty then throwError "invalid recursor motive"
    properFamily (← inferType xs.back!)

private def asBinder (x : Term) : TermElabM Ident := do
  if x.raw.isIdent then return ⟨x.raw⟩
  if x.raw.getKind == ``Lean.Parser.Term.hole then return mkIdent `unused
  throwErrorAt x "use a variable or wildcard here"

private def buildMinor (ctorName : Name) (fieldCount bindCount : Nat) (minor : Expr)
    (arms : Array CaseArm) : TermElabM Expr := do
  let mut matching := #[]
  for arm in arms do
    if let `(dtCtorPattern[ $tag:ident ; $_:num ; $_:num ; $ps:term,* ]) := arm.pattern then
      if ctorName.getString! == tag.getId.getString! then
        matching := matching.push (arm, ps.getElems)
    else if arm.pattern.raw.isIdent || arm.pattern.raw.getKind == ``Lean.Parser.Term.hole then
      throwErrorAt arm.ref "recursor cases require explicit constructor patterns"
    else
      throwErrorAt arm.ref "expected a constructor pattern in recursor cases"
  unless matching.size == 1 do
    if matching.isEmpty then throwError "missing recursor case for {ctorName}"
    throwError "duplicate recursor case for {ctorName}"
  let (arm, fields) := matching[0]!
  unless fields.size == fieldCount do throwErrorAt arm.ref "wrong constructor payload arity"
  forallBoundedTelescope minor (some bindCount) fun xs _ => do
    let required := xs.size - fieldCount
    let mut binders : Array (TSyntax ``Lean.Parser.Term.funBinder) ← fields.mapM fun x => do
      return ⟨(← asBinder x).raw⟩
    if let some hs := arm.hypotheses then
      unless hs.size == required do
        let expectedTypes : Array Expr ← (xs.extract fieldCount xs.size).mapM (fun x => inferType x)
        throwErrorAt arm.ref "expected {required} induction hypotheses with types {expectedTypes}"
      for h in hs do
        if let `(dtTypedPattern[ $pat:term ; $annotation:term ]) := h then
          let b ← asBinder pat
          binders := binders.push ⟨(← `(bracketedBinder| ($b:ident : $annotation))).raw⟩
        else
          binders := binders.push ⟨(← asBinder h).raw⟩
    else
      for _ in [:required] do
        binders := binders.push ⟨(← `(_)).raw⟩
    if binders.isEmpty then return ← typed arm.body minor
    typed (← `(fun $binders* => $(arm.body))) minor

private def recursorMatch (value ty : Expr) (mot : Option Term) (cases : Array CaseArm)
    (aux : Array (TSyntax `dtAux)) (result : Option Expr) : TermElabM Expr := do
  let ty ← whnf ty
  let some family := ty.getAppFn.constName? | throwError "match needs a known inductive family"
  let .recInfo rec ← getConstInfo (family ++ `rec) | throwError "no recursor for {ty}"
  let params := ty.getAppArgs.extract 0 rec.numParams
  let actuals := (ty.getAppArgs.extract rec.numParams ty.getAppNumArgs).push value
  let fn ← applyAll (← mkConstWithFreshMVarLevels rec.name) params
  let fnType ← inferType fn
  let mut caseSets := #[{ family := ← properFamily ty, mot := mot, cases := cases : CaseSet }]
  for group in aux do
    let `(dtAux| and $family:term motive ($m:term) { $arms:dtArm* }) := group
      | throwUnsupportedSyntax
    let target ← properFamily (← elabTerm family none (implicitLambda := false))
    caseSets := caseSets.push ⟨target, some m, ← arms.mapM parseArm⟩
  forallBoundedTelescope fnType (some rec.numMotives) fun motives tail => do
    let mut used : Array Nat := #[]
    let mut owners : Array Nat := #[]
    let mut applied := fn
    for m in motives do
      let target ← motiveFamily (← inferType m)
      let mut owner := none
      for i in [:caseSets.size] do
        if !used.contains i && (← isDefEq caseSets[i]!.family target) then
          owner := some i
          break
      let some i := owner | throwError "missing supplementary motive for {target}"
      used := used.push i
      owners := owners.push i
      let .forallE _ mt _ _ ← whnf (← inferType applied) | throwError "invalid recursor motive"
      let inst ← elaborateMotive mt caseSets[i]!.mot actuals result
      applied := mkApp applied inst
    unless used.size == caseSets.size do throwError "a supplementary motive does not match a recursor family"
    forallBoundedTelescope tail (some rec.numMinors) fun minors _ => do
      let mut seen := #[]
      let mut appliedMinor := applied
      for minor in minors do
        let (owner, ctor, numFields, count) ← forallTelescopeReducing (← inferType minor) fun binders target => do
          let some idx := motives.idxOf? target.getAppFn | throwError "invalid recursor case type {target}"
          let some major := target.getAppArgs.back? | throwError "invalid constructor result"
          let some ctor := major.getAppFn.constName? | throwError "expected a constructor"
          let info ← getConstInfoCtor ctor
          return (owners[idx]!, ctor, info.numFields, binders.size)
        let .forallE _ minorTy _ _ ← whnf (← inferType appliedMinor) | throwError "missing recursor case"
        let expr ← buildMinor ctor numFields count minorTy caseSets[owner]!.cases
        appliedMinor := mkApp appliedMinor expr
        seen := seen.push (owner, ctor.getString!)
      for i in [:caseSets.size] do
        for arm in caseSets[i]!.cases do
          if let `(dtCtorPattern[ $tag:ident ; $_:num ; $_:num ; $_:term,* ]) := arm.pattern then
            unless seen.contains (i, tag.getId.getString!) do
              throwErrorAt arm.ref "unreachable recursor case"
          else
            throwErrorAt arm.ref "expected an explicit constructor case"
      let term ← applyAll appliedMinor actuals
      let actual ← inferType term
      if let some t := result then
        unless ← isDefEq actual t do throwError "motive gives {actual}, expected {t}"
      return term

private def binderName (pat : Term) : TermElabM Name :=
  return (← asBinder pat).getId

private def sourceEquality (carrier left right : Expr) : TermElabM (Expr × Name) := do
  let name := `DTLUser.d_4571
  let some (.inductInfo family) := (← getEnv).find? name
    | throwError "respect requires a source-defined identity family Eq"
  let [refl] := family.ctors | throwError "Eq must have a single reflexive constructor"
  let r ← getConstInfoCtor refl
  unless family.numParams == 2 && family.numIndices == 1 && r.numFields == 0 do
    throwError "Eq must have a carrier, a fixed value, and one index with a nullary constructor"
  -- Validate the generic signature before specializing it. A constant or
  -- proof-irrelevant carrier must not make an unrelated family appear valid.
  let boxedFixed ← forallTelescope family.type fun xs sort => do
    unless xs.size == 3 && sort == .sort .zero do throwError "Eq must return Prop"
    let ty ← whnf (← inferType xs[0]!)
    let fixedType ← inferType xs[1]!
    let (singletonType, _) ← withLocalDeclD `value xs[0]! fun x => pack #[x]
    let boxed ← isDefEq fixedType singletonType
    unless ty.isSort && (boxed || (← isDefEq fixedType xs[0]!)) &&
        (← isDefEq (← inferType xs[2]!) singletonType) do
      throwError "Eq must be homogeneous identity"
    return boxed
  forallTelescope r.type fun xs target => do
    let es := target.getAppArgs
    unless xs.size == 2 && target.getAppFn.isConstOf name && es.size == 3 &&
        es[0]! == xs[0]! && es[1]! == xs[1]! do
      throwError "Eq's constructor must identify the fixed value with itself"
    let fixed ← if boxedFixed then tupleComponent xs[1]! 0 1 else pure xs[1]!
    unless ← isDefEq es[2]! (← pack #[fixed]).2 do
      throwError "Eq's constructor must identify the fixed value with itself"
  let f ← mkConstWithFreshMVarLevels name
  let .forallE _ s _ _ ← whnf (← inferType f) | throwError "invalid Eq signature"
  unless ← isDefEq (← inferType carrier) s do
    throwError "the source Eq cannot express equality at {carrier}"
  let fixed ← if boxedFixed then (·.2) <$> pack #[left] else pure left
  return (mkAppN f #[carrier, fixed, (← pack #[right]).2], refl)

private def nativeEquality (carrier left right sourceProof : Expr) : TermElabM Expr := do
  let eqType ← whnf (← inferType sourceProof)
  let sourceRec ← mkConstWithFreshMVarLevels (eqType.getAppFn.constName! ++ `rec)
  let recFn ← applyAll sourceRec (eqType.getAppArgs.extract 0 2)
  let .forallE _ motiveType _ _ ← whnf (← inferType recFn)
    | throwError "invalid source Eq recursor"
  let equality ← mkAppOptM ``Eq #[some carrier, some left, some right]
  let motion ← forallTelescope motiveType fun args result => do
    unless args.size == 2 && (← isDefEq result (.sort .zero)) do
      throwError "unexpected motive for source Eq"
    let body ← mkAppOptM ``Eq #[some carrier, some left, some (← tupleComponent args[0]! 0 1)]
    mkLambdaFVars args body
  let refl ← mkAppOptM ``Eq.refl #[some carrier, some left]
  let proof ← applyAll recFn #[motion, refl, (← pack #[right]).2, sourceProof]
  unless ← isDefEq (← inferType proof) equality do throwError "could not check the equality bridge"
  return proof

private def quotientMatch (value qType : Expr) (mot : Option Term)
    (arms : Array (TSyntax `dtArm)) (result : Option Expr) : TermElabM Expr := do
  let .const _ [u] := qType.getAppFn | throwError "invalid quotient carrier"
  let #[carrier, relation] := qType.getAppArgs | throwError "invalid quotient relation"
  let mk := mkAppN (Lean.mkConst ``Quot.mk [u]) #[carrier, relation]
  let mut representative := none
  let mut respectCase := none
  for arm in arms do
    if let `(dtArm| respect ($ids:ident,*) => $body:term) := arm then
      if respectCase.isSome then throwErrorAt arm "duplicate respect clause"
      let #[a,b,h] := ids.getElems | throwErrorAt arm "respect binds two representatives and a relation proof"
      respectCase := some (a.getId, b.getId, h.getId, body)
    else
      let parsed ← parseArm arm
      let `(dtCtorPattern[ $tag:ident ; $_:num ; $_:num ; $args:term,* ]) := parsed.pattern
        | throwErrorAt arm "quotient matches require a single .intro pattern"
      unless tag.getId == `m_696e74726f && args.getElems.size == 1 &&
          parsed.hypotheses.isNone && representative.isNone do
        throwErrorAt arm "quotient matches require one .intro pattern and no induction hypotheses"
      representative := some (← binderName args.getElems[0]!, parsed.body)
  let some (name, body) := representative | throwError "missing quotient .intro case"
  let (res, motion) ← withLocalDeclD `q qType fun q => do
    let res ← match mot with
      | some m =>
        let level ← mkFreshLevelMVar
        applyMotive m #[q] (.sort level)
      | none =>
        match result with
        | some t => pure (t.replace fun x => if x == value then some q else none)
        | none => withLocalDeclD name carrier fun a => do
          let tp ← inferType (← elabTerm body none)
          if tp.containsFVar a.fvarId! then
            throwError "a dependent quotient match needs a motive or expected type"
          pure tp
    let actual := res.replaceFVar q value
    if let some t := result then
      unless ← isDefEq t actual do throwError "quotient motive has result {actual}, expected {t}"
    return (actual, ← mkLambdaFVars #[q] res)
  if ← isProp res then
    if respectCase.isSome then throwError "proof-valued quotient matches do not take a respect clause"
    let branch ← withLocalDeclD name carrier fun a => do
      let e ← typed body (mkApp motion (mkApp mk a))
      mkLambdaFVars #[a] e
    return mkAppN (Lean.mkConst ``Quot.ind [u]) #[carrier, relation, motion, branch, value]
  withLocalDeclD `q qType fun q => do
    unless ← isDefEq (mkApp motion q) res do
      throwError "a computational quotient lift requires a constant result type"
    let some (aName,bName,hName,compatible) := respectCase
      | throwError "a computational quotient lift requires a respect clause"
    let branch ← withLocalDeclD name carrier fun a => do
      let e ← typed body res
      mkLambdaFVars #[a] e
    let compatibility ← withLocalDeclD aName carrier fun a => withLocalDeclD bName carrier fun b =>
      withLocalDeclD hName (mkAppN relation #[a,b]) fun h => do
        let left := mkApp branch a
        let right := mkApp branch b
        let (eqType, _) ← sourceEquality res left right
        let proof ← typed compatible eqType
        let native ← nativeEquality res left right proof
        mkLambdaFVars #[a,b,h] native
    let v ← getLevel res
    return mkAppN (Lean.mkConst ``Quot.lift [u,v]) #[carrier, relation, res, branch, compatibility, value]

syntax "dtInferBranch[" term "]" : term
elab_rules : term
  | `(dtInferBranch[ $body:term ]) => elabTerm body none

@[term_elab matchSyntax] def elaborateMatch : TermElab := fun stx type => do
  let subject : Term := ⟨stx[1]⟩
  let mot : Option Term := if stx[2].getNumArgs == 0 then none else some ⟨stx[2][2]⟩
  let arms := stx[3].getArgs.map fun a => (⟨a⟩ : TSyntax `dtArm)
  let value ← elabTerm subject none
  let ty ← inferType value
  let reduced ← whnf ty
  if reduced.getAppFn.isConstOf ``Quot then
    unless stx[4].getNumArgs == 0 do throwError "quotient matches do not take supplementary motives"
    return ← quotientMatch value reduced mot arms type
  let aux := stx[4].getArgs.map fun a => (⟨a⟩ : TSyntax `dtAux)
  let cases ← arms.mapM parseArm
  let indexed := match reduced.getAppFn.constName?.bind (← getEnv).find? with
    | some (.inductInfo family) => family.numIndices > 0
    | _ => false
  if (mot.isSome && indexed) || !aux.isEmpty || cases.any (·.hypotheses.isSome) then
    return ← recursorMatch value ty mot cases aux type
  if arms.isEmpty then
    return ← elabTerm (← `(nomatch $subject)) type
  let inferBranches ← if mot.isSome then pure false else
    match type with
    | some t => pure (← whnf t).isMVar
    | none => pure true
  let mut branches : Array (TSyntax ``Parser.Term.matchAlt) := #[]
  for arm in arms do
    let `(dtArm| | $pat:term $[with ($hypotheses:term,*)]? => $body:term) := arm
      | throwErrorAt arm "respect is allowed only on computational quotient matches"
    if hypotheses.isSome then throwErrorAt arm "recursive hypotheses require recursor elaboration"
    let rhs ← if inferBranches then `(dtInferBranch[$body]) else pure body
    for pat in ← flattenPattern pat ty do
      branches := branches.push (← `(matchAltExpr| | $pat => $rhs))
  let subjects := #[← `(matchDiscr| $subject:term)]
  let elaborate (alts : Array (TSyntax ``Parser.Term.matchAlt)) := do
    let term ← if let some m := mot then
      let level ← mkFreshLevelMVar
      let motiveTerm ← withLocalDeclD `subject ty fun x => do
        let result ← applyMotive m #[x] (.sort level)
        mkForallFVars #[x] result
      let motiveTerm ← Term.exprToSyntax motiveTerm
      `(match (motive := $motiveTerm) $[$subjects],* with $alts:matchAlt*)
    else
      `(match $[$subjects],* with $alts:matchAlt*)
    elabTermEnsuringType term type
  if cases.size > 1 && cases.back!.pattern.raw.isIdent then
    if let some (left, right, _, _) := ← sumParts ty then
      let tryArms alts := commitIfNoErrors? (withoutErrToSorry (withSynthesize (elaborate alts)))
      if let some result ← tryArms branches then
        return result
      if let `(matchAltExpr| | $pat => $rhs) := branches.back! then
        -- Lean's coverage check rejects a payload binding that leaves cases uncovered.
        for ctor in [left, right] do
          let alt ← `(matchAltExpr| | $(mkIdent ctor):ident $pat => $rhs)
          let narrowed := branches.pop.push alt
          if let some result ← tryArms narrowed then
            return result
  if indexed && type.isSome then
    -- Lean's pattern elaborator may not refine a projection from a boxed index.
    let tryMatch := commitIfNoErrors? (withoutErrToSorry (withSynthesize (elaborate branches)))
    if let some result ← tryMatch then return result
    let tryRecursor := recursorMatch value ty none cases #[] type
    if let some result ← commitIfNoErrors? (withoutErrToSorry (withSynthesize tryRecursor)) then
      return result
  elaborate branches

syntax "dtQuotient[" term ";" term "]" : term
elab_rules : term
  | `(dtQuotient[ $a:term ; $r:term ]) => do
    let carrier ← elabType a
    let sort ← getLevel carrier
    withLocalDeclD `x carrier fun x => do
      let family ← mkLambdaFVars #[x] carrier
      let pair ← if ← isProp carrier then mkAppM ``ProofPair #[carrier, family]
                 else mkAppOptM ``PSigma #[some carrier, some family]
      let boxed ← markTuple 2 pair
      withLocalDeclD `pair boxed fun p => do
        let fnType ← mkForallFVars #[p] (.sort .zero)
        let rel ← typed r fnType
        withLocalDeclD `a carrier fun a => withLocalDeclD `b carrier fun b => do
          let ctor ← if ← isProp carrier then
            mkAppOptM ``ProofPair.mk #[some carrier, some family, some a, some b]
          else mkAppOptM ``PSigma.mk #[some carrier, some family, some a, some b]
          let (box, arity, payload) ← tupleMark boxed
          let wrap ← specialized box #[arity, payload] boxed
          let rel ← mkLambdaFVars #[a, b] (mkApp rel (mkApp wrap ctor))
          return mkAppN (Lean.mkConst ``Quot [sort]) #[carrier, rel]

end DTL
