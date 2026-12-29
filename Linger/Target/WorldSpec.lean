module

public import Linger.Target.CoreSpec

public section

namespace Linger.Target.Remote.Transport

@[expose, reducible]
def Delivers (carry : List String → List UInt8 → Option (List UInt8)) (transport : Transport) :
    Prop :=
  ∀ bytes : List UInt8,
    carry (transport.command ++ ["linger", "serve"]) bytes = none ∨
      carry (transport.command ++ ["linger", "serve"]) bytes = some bytes

end Linger.Target.Remote.Transport
