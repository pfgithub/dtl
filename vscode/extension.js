const vscode = require('vscode');
const { LanguageClient, TransportKind } = require('vscode-languageclient/node');

let client;

async function activate(context) {
    const command = vscode.workspace.getConfiguration('dtl').get('serverPath', 'dt');
    const server = { command, args: ['lsp'], transport: TransportKind.stdio };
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
