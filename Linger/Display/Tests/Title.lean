module

import Linger.Display.CoreCode.Alert
import Linger.Display.CoreCode.Title
import Terminal.CoreCode.Title
meta import Linger.Display.CoreCode.Alert
meta import Linger.Display.CoreCode.Title
meta import Terminal.CoreCode.Title

namespace Linger.Display.Title.Tests

open Terminal.Title (maxChars)

example : compose "work" "" "" maxChars = "work" := by native_decide

example : compose "work" "" "1⚑ 2∙" maxChars = "work · 1⚑ 2∙" := by native_decide

example : compose "work" "editor" "" maxChars = "work · editor" := by native_decide

example : compose "work" "editor" "2∙" maxChars = "work · editor · 2∙" := by native_decide

example : compose "../my build ✓" "" "" maxChars = "../my build ✓" := by native_decide

example : compose "bad\x1bname" "" "" maxChars = "bad_name" := by native_decide

example :
    String.ofList
        (Terminal.Title.payload
          (compose "work" (String.ofList (List.replicate 500 'x')) "1∙" maxChars)) =
      "work · " ++ String.ofList (List.replicate 488 'x') ++ " · 1∙" := by
  native_decide

example : compose "work" "editor" "1∙" 9 = "work · 1∙" := by native_decide

/-- A title keeps the application's glyphs whole: a flag, or a heart and its VS16, that would end
past the room the capacity leaves is left out whole. -/
example : compose "s" "x🇫🇷" "" 6 = "s · x" ∧ compose "s" "x❤\uFE0F" "" 6 = "s · x" := by
  native_decide

/-- A notification keeps its glyphs whole: a flag, or a heart and its VS16, that would end past a
title's `maxChars` characters is left out whole. -/
example :
    Alert.text "s" (String.ofList (List.replicate 496 'a') ++ "🇫🇷") =
        ("s: " ++ String.ofList (List.replicate 496 'a')).toList ∧
      Alert.text "s" (String.ofList (List.replicate 496 'a') ++ "❤\uFE0F") =
        ("s: " ++ String.ofList (List.replicate 496 'a')).toList := by
  native_decide

end Linger.Display.Title.Tests
