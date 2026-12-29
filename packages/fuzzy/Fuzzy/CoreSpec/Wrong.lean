module

public import Fuzzy.CoreSpec

public section

namespace Fuzzy

@[expose]
def overmarks (align : String → String → Option Alignment) (query target : String) :
    Option Alignment := (align query target).map fun a => { a with marks := a.marks ++ [false] }

@[expose]
def unmarked (align : String → String → Option Alignment) (query target : String) :
    Option Alignment :=
  (align query target).map fun a => { a with marks := a.marks.map fun _ => false }

end Fuzzy
