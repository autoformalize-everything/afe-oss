import Bzip2.Bridge.Lifted.Library

/-! # Targets of the stream's allocator callbacks -/

namespace Bzip2.Bridge.Callback

/-- At positive depth the dispatcher forwards these names to the base environment. -/
def External (name : String) : Prop :=
  ∀ E fuel args, Library.call E fuel name args = none

/-- The allocator installed by Init or a caller-supplied allocator. -/
def Alloc (name : String) : Prop := name = "default_bzalloc" ∨ External name

/-- The deallocator installed by Init or a caller-supplied deallocator. -/
def Free (name : String) : Prop := name = "default_bzfree" ∨ External name

end Bzip2.Bridge.Callback
