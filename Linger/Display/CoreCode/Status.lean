module

public import Linger.Display.CoreSpec

public section

namespace Linger.Display.Status

def attentionOf (o : Obs) : Attention :=
  if o.asks then .asked else if o.unseen then .unread else .none

def stateOf (o : Obs) : State :=
  if !o.known then .unknown
  else
    match o.exit with
    | some 0 => .exitedOk
    | some _ => .exitedBad
    | none =>
      if !o.daemonUp then .resumable
      else
        match o.progress with
        | some .error => .errored
        | some .paused => .paused
        | some .normal | some .indeterminate => .working
        | none => if o.running then .working else .idle

def classify (o : Obs) : Status := ⟨attentionOf o, stateOf o⟩

def mark : Attention → Char
  | .asked => '⚑'
  | .unread => '∙'
  | .none => ' '

def icon : State → Char
  | .unknown => '?'
  | .exitedBad => '✗'
  | .exitedOk => '✓'
  | .resumable => '~'
  | .errored => '!'
  | .paused => '⣤'
  | .working => '⣷'
  | .idle => '⣀'

def name : State → String
  | .unknown => "unknown"
  | .exitedBad => "exited-bad"
  | .exitedOk => "exited-ok"
  | .resumable => "resumable"
  | .errored => "running-error"
  | .paused => "paused"
  | .working => "working"
  | .idle => "idle"

def ofName : String → State
  | "exited-bad" => .exitedBad
  | "exited-ok" => .exitedOk
  | "resumable" => .resumable
  | "running-error" => .errored
  | "paused" => .paused
  | "working" => .working
  | "idle" => .idle
  | _ => .unknown

def attentionName : Attention → String
  | .asked => "asked"
  | .unread => "unread"
  | .none => "none"

def ofAttentionName : String → Attention
  | "asked" => .asked
  | "unread" => .unread
  | _ => .none

def progressName : Option Terminal.Mediation.Progress → String
  | some .normal => "normal"
  | some .error => "error"
  | some .indeterminate => "indeterminate"
  | some .paused => "paused"
  | none => "none"

def progressOfName : String → Option Terminal.Mediation.Progress
  | "normal" => some .normal
  | "error" => some .error
  | "indeterminate" => some .indeterminate
  | "paused" => some .paused
  | _ => none

def counted : List Attention := [.asked, .unread]

private def attentionCounts (attentions : List Attention) : List (Attention × Nat) :=
  counted.filterMap fun a =>
    let count := attentions.count a
    if count == 0 then none else some (a, count)

def summary (attentions : List Attention) : String :=
  String.intercalate " "
    ((attentionCounts attentions).map fun (a, count) => (toString count).push (mark a))

def legend : List String :=
  "Attention" :: counted.map (fun a => legendLine (mark a) a.meaning) ++
    "State" :: State.listed.map fun st => legendLine (icon st) st.meaning

end Linger.Display.Status

namespace Linger.Display

def status : Statuses where
  classify := Status.classify
  mark := Status.mark
  icon := Status.icon
  legend := Status.legend
  summary := Status.summary
  attentionName := Status.attentionName
  ofAttentionName := Status.ofAttentionName
  name := Status.name
  ofName := Status.ofName

end Linger.Display
