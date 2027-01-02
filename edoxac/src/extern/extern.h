#ifndef EDOXA_EXTERN_GLUE_H
#define EDOXA_EXTERN_GLUE_H

#include <string>
#include <vector>

#include "hlds/hlds.h"

// The C++ code between Edoxa and the C or C++ of the extern blocks, and what
// they ask to link. Text is empty if the program has none. Likewise the Rust
// code of extern rust and export rust: the module edoxa of a crate.
struct ExternGlue {
  std::string Text;
  std::vector<std::string> IncludeDirs; // the folders of the modules
  std::vector<std::string> Libs, Files;
  std::string Rust;                                 // the module edoxa
  std::string RustRoot;                             // a crate with it and the files of the blocks; empty without extern rust
  std::vector<std::pair<std::string, int>> RustFrom; // for each line of Rust, the declaration that it comes from, or ""
};

// After type checking. False after an error.
bool externGlue(const Program &P, ExternGlue &Out);

// "..." in C and Rust
std::string cString(const std::string &S);

#endif
