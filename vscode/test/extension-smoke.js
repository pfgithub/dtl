const assert = require('node:assert/strict');
const vscode = require('vscode');

async function waitForDiagnostics(uri, predicate) {
    for (let attempt = 0; attempt < 60; attempt++) {
        if (predicate(vscode.languages.getDiagnostics(uri))) {
            return;
        }
        await new Promise(resolve => setTimeout(resolve, 250));
    }
    assert.fail(`Unexpected diagnostics: ${JSON.stringify(vscode.languages.getDiagnostics(uri))}`);
}

async function run() {
    const executable = process.env.DTL_SMOKE_DT;
    assert.ok(executable, 'DTL_SMOKE_DT must name the local checker executable');
    await vscode.workspace.getConfiguration('dtl').update(
        'serverPath', executable, vscode.ConfigurationTarget.Global
    );
    const extension = vscode.extensions.getExtension('dtl.dtl');
    assert.ok(extension, 'DTL extension was not installed or loaded');
    await extension.activate();

    const document = await vscode.workspace.openTextDocument({
        language: 'dtl',
        content: 'P: Prop = enum { intro }\nexample: P = .intro\nblock: P={\n ->example\n}\n',
    });
    await vscode.window.showTextDocument(document);
    let hovers = [];
    for (let attempt = 0; attempt < 60; attempt++) {
        hovers = await vscode.commands.executeCommand(
            'vscode.executeHoverProvider', document.uri, new vscode.Position(1, 1)
        );
        if (hovers?.length) {
            break;
        }
        await new Promise(resolve => setTimeout(resolve, 250));
    }
    assert.ok(hovers.some(hover => hover.contents.some(part => part.value.includes('example: P'))));
    const definitions = await vscode.commands.executeCommand(
        'vscode.executeDefinitionProvider', document.uri, new vscode.Position(1, 16)
    );
    assert.equal(definitions.length, 1);
    const target = definitions[0].targetSelectionRange || definitions[0].range;
    assert.equal(target.start.line, 0);
    assert.equal(vscode.languages.getDiagnostics(document.uri).length, 0);
    const edits = await vscode.commands.executeCommand(
        'vscode.executeFormatDocumentProvider', document.uri, { insertSpaces: true, tabSize: 2 }
    );
    assert.ok(edits.length);
    const formatting = new vscode.WorkspaceEdit();
    formatting.set(document.uri, edits);
    assert.ok(await vscode.workspace.applyEdit(formatting));
    assert.match(document.getText(), /block: P = \{\n  -> example\n\}/);

    const proof = document.lineAt(1).text;
    const line = document.lineAt(1).range;
    const breakProof = new vscode.WorkspaceEdit();
    breakProof.replace(document.uri, line, proof.replace('.intro', '.missing'));
    assert.ok(await vscode.workspace.applyEdit(breakProof));
    await waitForDiagnostics(document.uri, diagnostics =>
        diagnostics.some(diagnostic => diagnostic.message.includes('unknown constructor')));
    const repairProof = new vscode.WorkspaceEdit();
    repairProof.replace(document.uri, document.lineAt(1).range, proof);
    assert.ok(await vscode.workspace.applyEdit(repairProof));
    await waitForDiagnostics(document.uri, diagnostics => diagnostics.length === 0);
    console.log("DTL extension smoke passed");
}

module.exports = { run };
