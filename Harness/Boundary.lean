import Harness.Security

/-!
# Trust / execution boundary

This file does **not** prove that a project should be written in TypeScript or Rust.
It proves the language-independent boundary:

- untrusted plugins cannot run in the host address space;
- trusted plugins may run in-process;
- native in-process plugins are not isolated, regardless of source language.

The actual choice of TS vs Rust remains an implementation/performance decision.
-/

namespace Harness.Boundary

inductive Trust where
  | trusted
  | untrusted
  deriving Repr, DecidableEq

inductive Mode where
  | inProcess
  | nativePlugin
  | wasm
  | separateProcess
  deriving Repr, DecidableEq

/-- Only WASM or a separate process provide an isolation boundary. -/
def isolated : Mode → Prop
  | .inProcess => False
  | .nativePlugin => False
  | .wasm => True
  | .separateProcess => True

/-- A plugin execution is safe if it is trusted or isolated. -/
def safe (t : Trust) (m : Mode) : Prop :=
  t = .trusted ∨ isolated m

theorem untrusted_requires_isolation (m : Mode)
    (h : safe .untrusted m) : isolated m := by
  rcases h with ht | hm
  · cases ht
  · exact hm

theorem untrusted_not_in_process :
    ¬ safe .untrusted .inProcess := by
  intro h
  have hi := untrusted_requires_isolation .inProcess h
  exact hi

theorem trusted_in_process_safe :
    safe .trusted .inProcess := Or.inl rfl

/-- Rust/native dylib still shares the host address space. -/
theorem native_plugin_not_isolated :
    ¬ isolated .nativePlugin := by
  intro h
  exact h

end Harness.Boundary
