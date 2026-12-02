import Game.Levels.Union

open Set

namespace STG4

variable {U : Type}

World "Combination"
Level 1
Title "Complement of a union"

Introduction
"
There is more than one way to do the proof in this level.  Since the proof involves complements of
sets, negative statements will arise in the course of the proof.  This suggests two possible techniques.
You may be able to use the `push Not` tactic to reexpress some negative statements as equivalent
positive statements.  And you may find proof by contradiction useful.

One more hint:  A statement of the form `x ∉ A ∪ B` may appear at some point in the proof.
Remember that this means `¬x ∈ A ∪ B`, so you can use the theorem `mem_union` to rewrite it
as `¬(x ∈ A ∨ x ∈ B)`.
"

TheoremTab "ᶜ"

/-- For any sets `A` and `B`, `compl_union A B` is a proof of the
statement `(A ∪ B)ᶜ = Aᶜ ∩ Bᶜ`.  In Mathlib, the name of this theorem is `Set.compl_union`. -/
TheoremDoc STG4.compl_union as "compl_union" in "ᶜ"

/-- For any sets $A$ and $B$, $(A \cup B)^c = A^c \cap B^c$. -/
Statement compl_union (A B : Set U) : (A ∪ B)ᶜ = Aᶜ ∩ Bᶜ := by
  ext x
  Hint "The most efficient way to do this proof is to write out the meanings of all set theory
  notation first."
  rewrite [mem_compl_iff, mem_union]
  rewrite [mem_inter_iff, mem_compl_iff, mem_compl_iff]
  Hint "Although the goal is not a negative statement, it contains a negative statement that can
  be reexpressed as an equivalent positive statement.  The `push Not` tactic will find that
  statement and reexpress it."
  push Not
  rfl
