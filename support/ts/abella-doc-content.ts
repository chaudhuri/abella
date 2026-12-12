/*
 * This file is part of Abella
 * Copyright (C) 2026  Inria
 * See LICENSE for licensing details.
 */

import { escapeHtml } from "./abella-doc-sequent";

function isPresent<A>(arg: A | null | undefined): A {
  if (arg === undefined || arg === null) throw new Error("Bug: isPresent()");
  return arg;
}

// String literals and comments, scanned as the lexer does: whichever
// opener comes first wins, and block comments nest. Keyword and
// operator highlighting must not fire inside these ranges; e.g. the
// `sigma` in `Import "lambda-sigma".` is part of a file name.
function literalAndCommentRanges(
  source: string,
  start: number,
  stop: number,
): Array<[number, number]> {
  const ranges: Array<[number, number]> = [];
  let i = start;
  while (i < stop) {
    let end: number | undefined;
    if (source[i] === '"') {
      const close = source.indexOf('"', i + 1);
      end = close === -1 ? stop : Math.min(close + 1, stop);
    } else if (source[i] === "%") {
      const newline = source.indexOf("\n", i);
      end = newline === -1 ? stop : Math.min(newline, stop);
    } else if (source[i] === "/" && i + 1 < stop && source[i + 1] === "*") {
      let depth = 1;
      end = i + 2;
      while (end < stop && depth > 0) {
        if (source[end] === "/" && end + 1 < stop && source[end + 1] === "*") {
          depth++;
          end += 2;
        } else if (
          source[end] === "*" && end + 1 < stop && source[end + 1] === "/"
        ) {
          depth--;
          end += 2;
        } else {
          end++;
        }
      }
    }
    if (end === undefined) {
      i++;
    } else {
      ranges.push([i, end]);
      i = end;
    }
  }
  return ranges;
}

export class Content {
  readonly source: string;
  marks: Array<[number, string]>;
  private dirty: boolean;

  constructor(source: string) {
    this.source = source;
    this.marks = new Array();
    this.dirty = false;
  }

  addMark(pos: number, thing: string) {
    if (pos < 0 || pos > this.source.length) {
      throw new Error(`bug: Content.addMark(${pos}, ${thing}, limit=${this.source.length})`);
      // console.log(`bug: Content.addMark(${pos}, ${thing}, limit=${this.source.length})`);
      // return;
    }
    this.marks.push([pos, thing]);
    this.dirty = true;          // [HACK] optimizable?
  }

  fontify(start: number, stop: number, rex: RegExp, cls: string) {
    if (start < 0 || start > stop || stop > this.source.length) {
      throw new Error(`bug: Content.fontify(${start}, ${stop}, ..., ${cls})`);
      // console.log(`bug: Content.fontify(${start}, ${stop}, ..., ${cls})`);
      // return;
    }
    const masked = literalAndCommentRanges(this.source, start, stop);
    const extract = this.source.slice(start, stop);
    for (let match of extract.matchAll(rex)) {
      const matchStart = start + isPresent(match.index);
      const matchStop = matchStart + match[0].length;
      if (matchStop > stop) continue;
      const inMasked = masked.some(
        ([rangeStart, rangeEnd]) =>
          matchStart < rangeEnd && rangeStart < matchStop);
      if (inMasked) continue;
      this.addMark(matchStart, `<span class="${cls}">`);
      this.addMark(matchStop, `</span>`);
    }
  }

  toString(): string {
    if (this.dirty) {
      this.marks.sort((a, b) => a[0] - b[0]);
      this.dirty = false;
    }
    const marks = this.marks.values();
    let result = "";
    let curPos = 0;
    while (curPos < this.source.length) {
      const next = marks.next();
      if (next.done) break;
      const [nextMarkPos, nextMark] = next.value;
      if (nextMarkPos < curPos)
        throw new Error(`bug: Content.toString(curPos = ${curPos}, nextMarkPos = ${nextMarkPos})`);
      result += escapeHtml(this.source.slice(curPos, nextMarkPos));
      curPos = nextMarkPos;
      result += nextMark;
    }
    if (curPos < this.source.length)
      result += escapeHtml(this.source.slice(curPos, this.source.length));
    return result;
  }
}
