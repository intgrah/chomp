import Mathlib.Data.Finset.Card
import Mathlib.Order.Basic

open Finset

universe u

variable {α : Type u} [PartialOrder α] [OrderBot α] [DecidableLE α]

@[ext]
structure Board (α : Type u) [PartialOrder α] [OrderBot α] where
  pieces : Finset α
  bot_mem : ⊥ ∈ pieces
  down_closed : ∀ p ∈ pieces, ∀ q ≤ p, q ∈ pieces

structure Move (b : Board α) where
  p : α
  mem : p ∈ b.pieces
  ne_bot : p ≠ ⊥

abbrev Board.move (b : Board α) (m : Move b) : Board α where
  pieces := { q ∈ b.pieces | ¬m.p ≤ q }
  bot_mem := by simp [b.bot_mem, m.ne_bot]
  down_closed := by grind [b.down_closed]

def Board.winning (b : Board α) : Prop :=
  ∃ m, ¬(b.move m).winning
-- To be a valid definition, we need to show that `b` decreases, i.e. the game terminates
termination_by #b.pieces decreasing_by
  change #(b.move m).pieces < #b.pieces
  apply card_lt_card
  apply filter_ssubset.mpr
  exact ⟨m.p, m.mem, not_not_intro le_rfl⟩

/--
Lemma: from board `b₀`, suppose we make moves `m₁` then `m₂`, reaching board `b₂`.
If `m₂` subsumes `m₁`, then `b₂` is reachable from `b₀` in one move.
-/
lemma Board.move_move {b₀ : Board α} (m₁ : Move b₀) (m₂ : Move (b₀.move m₁))
    (hm : m₂.p ≤ m₁.p) : ∃ m, b₀.move m = (b₀.move m₁).move m₂ := by
  use ⟨m₂.p, mem_of_mem_filter m₂.p m₂.mem, m₂.ne_bot⟩
  ext x
  apply Iff.intro <;> intro hx
  · replace ⟨hx, hx₁₂⟩ := mem_filter.mp hx
    have hx₁ : ¬m₁.p ≤ x := fun h => hx₁₂ (hm.trans h)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hx, hx₁⟩, hx₁₂⟩
  · replace ⟨hx, hx₂⟩ := mem_filter.mp hx
    replace ⟨hx, hx₁⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx, hx₂⟩

def Board.HasTop (b : Board α) : Prop :=
  ∃ top ∈ b.pieces, (∀ a ∈ b.pieces, a ≤ top) ∧ top ≠ ⊥

/-- Chomp theorem: if the board contains a top element, then it is winning. -/
theorem Board.winning_of_hasTop {b₀ : Board α} : b₀.HasTop → b₀.winning := by
  intro ⟨top, top_mem, le_top, top_ne_bot⟩
  -- Suppose P1 plays the top element
  let m₁ : Move b₀ := ⟨top, top_mem, top_ne_bot⟩
  -- The resulting board is either winning or losing
  by_cases hw : (b₀.move m₁).winning
  · -- Suppose it is winning
    unfold winning at hw
    -- That is, P2 has a winning reply `m₂`
    have ⟨m₂, hnwin⟩ := hw
    -- Note that `m₂.p` must have been in the original board
    have hm₂_mem : m₂.p ∈ b₀.pieces :=
      Finset.mem_of_mem_filter m₂.p m₂.mem
    -- And note that `m₂.p` must subsume the top element too
    have hm₂_le : m₂.p ≤ top := le_top m₂.p hm₂_mem
    -- Hence by the lemma, P1 could have made this move from `b₀`
    have ⟨msteal, msteal_spec⟩ := move_move m₁ m₂ hm₂_le
    -- Therefore, `b₀` is winning
    unfold winning
    exact ⟨msteal, fun hw' => hnwin (msteal_spec ▸ hw')⟩
  · -- Suppose it is losing. Then our initial move was correct, so `b₀` was winning
    unfold winning
    exact ⟨m₁, hw⟩

noncomputable def Board.winning_move {b₀ : Board α} (htop : b₀.HasTop) : Move b₀ := by
  have := winning_of_hasTop htop
  unfold winning at this
  exact this.choose
