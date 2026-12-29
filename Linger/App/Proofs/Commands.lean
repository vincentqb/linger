module

import all Linger.App.CoreSpec
import all Linger.App.CoreSpec.Commands
import all Linger.App.CoreCode.Commands
import all Linger.Session.CoreCode.Build

namespace Linger.App.Commands

theorem mem_all (op : Op) : op ∈ Op.all := by cases op <;> decide

theorem all_nodup : Op.all.Nodup := by decide

theorem table_ops : table.map (·.op) = Op.all := by decide

theorem words_nodup : (table.map (·.word)).Nodup := by decide

theorem table_ne_nil : table ≠ [] := by decide

theorem usageLine_eq (command : Command) :
    usageLine command =
      if command.args.isEmpty then s!"usage: linger {command.word}"
      else s!"usage: linger {command.word} {command.args}" := rfl

theorem lookup_word : ∀ command ∈ table, lookup command.word = some command := by decide

theorem lookup_mem {word : String} {command : Command} (found : lookup word = some command) :
    command ∈ table ∧ command.word = word := by
  unfold lookup at found
  exact ⟨List.mem_of_find?_eq_some found, by simpa using List.find?_some found⟩

theorem op_inj : ∀ a ∈ table, ∀ b ∈ table, a.op = b.op → a = b := by decide

theorem complete (op : Op) : ∃ word, (lookup word).map (·.op) = some op := by
  obtain ⟨command, member, rfl⟩ : ∃ command ∈ table, command.op = op := by cases op <;> decide
  exact ⟨command.word, by simp [lookup_word command member]⟩

theorem one_spelling (op : Op) :
    ∃ word,
      (lookup word).map (·.op) = some op ∧
        ∀ other, (lookup other).map (·.op) = some op → other = word := by
  obtain ⟨command, member, rfl⟩ : ∃ command ∈ table, command.op = op := by cases op <;> decide
  refine ⟨command.word, by simp [lookup_word command member], ?_⟩
  intro word named
  cases found : lookup word with
  | none => simp [found] at named
  | some other =>
    simp only [found, Option.map_some, Option.some.injEq] at named
    obtain ⟨otherMember, rfl⟩ := lookup_mem found
    rw [op_inj _ otherMember _ member named]

theorem helpLines_eq : helpLines = table.map helpLine := rfl

theorem helpLine_word (command : Command) : ∃ rest, helpLine command = command.word ++ " " ++ rest :=
  ⟨_, rfl⟩

theorem usageLine_args (command : Command) (h : command.args.isEmpty = false) :
    usageLine command = s!"usage: linger {command.word} {command.args}" := by simp [usageLine, h]

theorem versionLine_eq :
    versionLine =
      "linger " ++ Terminal.Mediation.versionNumber ++ " build " ++
          toString Linger.Session.Build.number ++ " serve " ++ Linger.App.Serve.protocolVersion :=
  rfl

theorem hardcoded_ne :
    "linger " ++ Terminal.Mediation.versionNumber ++ " build " ++ toString (241 : Nat) ++ " serve " ++
        Linger.App.Serve.protocolVersion ≠
      "linger " ++ Terminal.Mediation.versionNumber ++ " build " ++
          toString Linger.Session.Build.number ++ " serve " ++ Linger.App.Serve.protocolVersion := by
  intro same
  simp only [String.append_left_inj, String.append_right_inj] at same
  have digits : Nat.toDigits 10 241 = Nat.toDigits 10 Linger.Session.Build.number := by
    rw [← Nat.toList_repr, ← Nat.toList_repr, ← Nat.toString_eq_repr, ← Nat.toString_eq_repr, same]
  have built : (241 : Nat) = Linger.Session.Build.number := by
    rw [← Nat.ofDigitChars_ten_toDigits (n := 241),
      ← Nat.ofDigitChars_ten_toDigits (n := Linger.Session.Build.number), digits]
  exact (by decide +kernel : Linger.Session.Build.number ≠ 241) built.symm

end Linger.App.Commands
