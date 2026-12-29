module

public import Linger.Session.CoreSpec

public section

namespace Linger.Session.Disk

def putsBack (f : Fence) (ahead : Bool) (k : Kind) : Bool := !ahead && undoes f k

end Linger.Session.Disk
