const vscode = require('vscode');
const { LanguageClient, TransportKind } = require('vscode-languageclient/node');

let client;

async function activate(context) {
    const config = vscode.workspace.getConfiguration('dtl');
    const command = config.get('serverPath', 'dt');
    const args = [...config.get('serverArgs', []), 'lsp'];
    const server = { command, args, transport: TransportKind.stdio };
    const options = { documentSelector: [{ language: 'dtl' }] };
    client = new LanguageClient('dtl', 'DTL', server, options);
    context.subscriptions.push(client);
    await client.start();
}

async function deactivate() {
    if (client) {
        await client.stop();
        client = undefined;
    }
}

module.exports = { activate, deactivate };
