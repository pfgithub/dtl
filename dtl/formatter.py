"""Format a parsed DTL document while retaining its comments and separators."""

from .syntax import CLOSERS, KEYWORDS, Parser


CONTINUATIONS = {"=", "=>", "::", ":", "|", "."}
CALL_KEYWORDS = {"Prop", "Type", "Sort", "quotient"}


def space_between(left, right):
    if right.startswith("//"):
        return " "
    if right in (")", ">", ",", ";", ":"):
        return ""
    if left in ("(", "<", ".", "@") or (left, right) == ("{", "}"):
        return ""
    if right in ("(", "<", ".", "@") and (
            left in CALL_KEYWORDS or left in CLOSERS or
            (left not in KEYWORDS and (left[-1].isalnum() or left[-1] == "_"))):
        return ""
    return " "


def format_source(source, indent="  "):
    parser = Parser(source)
    _, errors = parser.file()
    if errors:
        raise errors[0]
    tokens = [token for token in parser.source_tokens
              if not token.text.isspace() or token.text.startswith(("\r", "\n"))]
    layout = parser.layout
    newline = next((token.text for token in tokens if token.text in ("\n", "\r\n", "\r")), "\n")

    lines, parts, stack = [], [], []
    line_depth = depth = breaks = 0
    previous = last_code = ""

    for index, token in enumerate(tokens):
        word = token.text
        if word.startswith(("\r", "\n")):
            breaks += 1
            continue

        base = stack[-1] + 1 if stack else 0
        if token.start in layout.multiline_closers:
            depth = stack.pop()
            breaks = max(breaks, 1)
        elif breaks:
            depth = base + int(last_code in CONTINUATIONS)

        if breaks:
            if parts:
                lines.append(indent * line_depth + "".join(parts))
                parts = []
                if breaks > 1:
                    lines.append("")
            previous = ""
            line_depth = depth
            breaks = 0

        if previous:
            parts.append(" " if token.start in parser.function_bodies else space_between(previous, word))
        parts.append(word)
        previous = word
        if not word.startswith("//"):
            last_code = word

        if token.start in layout.multiline_openers:
            stack.append(line_depth)
            following = tokens[index + 1].text
            if not following.startswith(("//", "\r", "\n")):
                breaks = 1

    if parts:
        lines.append(indent * line_depth + "".join(parts))
    return newline.join(lines) + newline if lines else ""
