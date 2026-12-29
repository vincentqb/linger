module

public import Os.CoreSpec

public section

namespace Os.Lock

def attempts : Nat := 8

def next (attempt : Nat) (named : Bool) : Next := Next.of attempts attempt named

end Os.Lock
