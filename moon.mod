// Learn more about moon.mod configuration:
// https://docs.moonbitlang.com/en/latest/toolchain/moon/module.html
//
// To add a dependency, run this command in your terminal:
//   moon add moonbitlang/async
//
// Or manually declare it in `import`, for example:
// import {
//   "moonbitlang/async@0.22.11",
// }

name = "moonbit-community/why3"

version = "0.1.1"

readme = "README.mbt.md"

repository = ""

license = "LGPL-2.1-only WITH OCaml-LGPL-linking-exception"

keywords = [ ]

preferred_target = "wasm-gc"

description = ""

import {
  "moonbitlang/async@0.22.11",
  "moonbit-community/prettyprinter@0.4.12",
  "moonbitlang/x@0.5.10",
}
