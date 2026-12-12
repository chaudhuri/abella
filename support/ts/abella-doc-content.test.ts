/*
 * This file is part of Abella
 * Copyright (C) 2026  Inria
 * See LICENSE for licensing details.
 */

import { test } from "node:test";
import assert from "node:assert/strict";
import { Content } from "./abella-doc-content";

function fontified(source: string, rex: RegExp): string {
  const content = new Content(source);
  content.fontify(0, source.length, rex, "s-tm");
  return content.toString();
}

const keywordRex = /\b(forall|sigma)\b/g;
const wrapped = (word: string) => `<span class="s-tm">${word}</span>`;

test("fontify does not highlight inside the quoted import name", () => {
  const source = 'Import "lambda-sigma".';
  const content = new Content(source);
  content.fontify(0, source.length, keywordRex, "s-tm");
  content.fontify(0, source.length, /\b(Import)\b/g, "s-tb");
  // The link that loadModule wraps around the quoted name.
  content.addMark(
    source.indexOf('"') + 1, '<a href="/lambda-sigma" class="ln">');
  content.addMark(source.lastIndexOf('"'), "</a>");
  assert.equal(
    content.toString(),
    '<span class="s-tb">Import</span> &quot;' +
      '<a href="/lambda-sigma" class="ln">lambda-sigma</a>&quot;.'
  );
});

test("fontify does not highlight operators inside a quoted string", () => {
  assert.equal(
    fontified('Set load_path "a.b;c".', /[.;]/g),
    'Set load_path &quot;a.b;c&quot;<span class="s-tm">.</span>'
  );
});

test("fontify highlights keywords after a closing quote", () => {
  assert.equal(
    fontified('"forall" forall', keywordRex),
    `&quot;forall&quot; ${wrapped("forall")}`
  );
});

test("fontify does not highlight inside % comments", () => {
  assert.equal(
    fontified('forall % " sigma\nsigma', keywordRex),
    `${wrapped("forall")} % &quot; sigma\n${wrapped("sigma")}`
  );
  assert.equal(
    fontified("%:forall: forall\nforall", keywordRex),
    `%:forall: forall\n${wrapped("forall")}`
  );
});

test("fontify does not highlight inside nested block comments", () => {
  assert.equal(
    fontified("/* forall /* sigma */ forall */ forall", keywordRex),
    `/* forall /* sigma */ forall */ ${wrapped("forall")}`
  );
  assert.equal(
    fontified('/* " */ forall', keywordRex),
    `/* &quot; */ ${wrapped("forall")}`
  );
});

test("comment openers inside a string do not start a comment", () => {
  assert.equal(
    fontified('"/* forall" forall', keywordRex),
    `&quot;/* forall&quot; ${wrapped("forall")}`
  );
  assert.equal(
    fontified('"% forall" forall', keywordRex),
    `&quot;% forall&quot; ${wrapped("forall")}`
  );
});

test("an unterminated string masks the rest of the range", () => {
  assert.equal(
    fontified('forall "sigma', keywordRex),
    `${wrapped("forall")} &quot;sigma`
  );
});
