module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.Interval.Finset.Nat

/-!
Finite extension of a Sidon prefix. A conflict cover can use any of the
three large marks. The modular construction needs to inspect conflicts
only at prefix marks whose residues are absent from the large block.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos44

open Finset

/-- Sidonicity for ordinary sums, allowing equal summands. -/
def Sidon (S : Finset ℕ) : Prop :=
  ∀ ⦃x y z w : ℕ⦄, x ∈ S → y ∈ S → z ∈ S → w ∈ S → x + y = z + w →
    (x = z ∧ y = w) ∨ (x = w ∧ y = z)

/-- A set of deletions meeting every equality of two large summands with a mixed sum. -/
def Covers (A B D : Finset ℕ) : Prop :=
  ∀ ⦃a x y z : ℕ⦄, a ∈ A → x ∈ B → y ∈ B → z ∈ B → x + y = z + a →
    x ∈ D ∨ y ∈ D ∨ z ∈ D

/-- A record of the two summands, their result and the prefix mark. -/
abbrev Conflict := ℕ × ℕ × ℕ × ℕ

/-- Each conflict is recorded with its summands in increasing order, including ties. -/
def conflicts (A B : Finset ℕ) : Finset Conflict :=
  (B ×ˢ B ×ˢ B ×ˢ A).filter fun c =>
    c.1 ≤ c.2.1 ∧ c.1 + c.2.1 = c.2.2.1 + c.2.2.2

/-- A summand used by several prefix marks is charged just once. -/
def smallerSummands (A B : Finset ℕ) : Finset ℕ :=
  (conflicts A B).image Prod.fst

theorem smallerSummands_card (A B : Finset ℕ) :
    (smallerSummands A B).card ≤ (conflicts A B).card :=
  card_image_le

private theorem cover_ordered {A B D : Finset ℕ}
    (h : ∀ c ∈ conflicts A B, c.1 ∈ D ∨ c.2.1 ∈ D ∨ c.2.2.1 ∈ D) :
    Covers A B D := by
  have pick {a x y z : ℕ} (ha : a ∈ A) (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B)
      (he : x + y = z + a) (hle : x ≤ y) : (x, y, z, a) ∈ conflicts A B :=
    mem_filter.mpr ⟨mk_mem_product hx (mk_mem_product hy (mk_mem_product hz ha)), hle, he⟩
  intro a x y z ha hx hy hz he
  rcases le_total x y with hxy | hyx
  · exact h _ (pick ha hx hy hz he hxy)
  · exact or_left_comm.mp (h _ (pick ha hy hx hz ((Nat.add_comm y x).trans he) hyx))

theorem smallerSummands_cover (A B : Finset ℕ) : Covers A B (smallerSummands A B) := by
  apply cover_ordered
  intro c hc
  exact Or.inl (mem_image_of_mem Prod.fst hc)

/-- The positive differences in the prefix. -/
def gaps (A : Finset ℕ) : Finset ℕ :=
  ((A ×ˢ A).filter fun p => p.1 < p.2).image fun p => p.2 - p.1

/-- Pairs in the large block that repeat a positive prefix difference. -/
def repeatedPairs (A B : Finset ℕ) : Finset (ℕ × ℕ) :=
  (B ×ˢ B).filter fun p => p.1 < p.2 ∧ p.2 - p.1 ∈ gaps A

/-- Delete just the larger endpoint of each such pair. -/
def repeatedEnds (A B : Finset ℕ) : Finset ℕ :=
  (repeatedPairs A B).image Prod.snd

theorem repeatedEnds_card (A : Finset ℕ) {B : Finset ℕ} (hB : Sidon B) :
    (repeatedEnds A B).card ≤ A.card.choose 2 := by
  calc
    (repeatedEnds A B).card ≤ (repeatedPairs A B).card := card_image_le
    _ ≤ (gaps A).card := by
      apply card_le_card_of_injOn (fun p : ℕ × ℕ => p.2 - p.1)
      · intro p hp
        exact (mem_filter.mp hp).2.2
      · rintro ⟨x, y⟩ hxy ⟨z, w⟩ hzw h
        obtain ⟨hp, hlt, _⟩ := mem_filter.mp hxy
        obtain ⟨hq, hlt', _⟩ := mem_filter.mp hzw
        obtain ⟨hx, hy⟩ := mem_product.mp hp
        obtain ⟨hz, hw⟩ := mem_product.mp hq
        change y - x = w - z at h
        have pair := hB hy hz hw hx (by omega)
        apply Prod.ext <;> omega
    _ ≤ A.card.choose 2 := by
      unfold gaps
      exact card_image_le.trans card_product_filter_lt.le

private theorem mixed_unique {A B C : Finset ℕ} (hC : C ⊆ B)
    (hclean : ∀ ⦃x⦄, x ∈ C → x ∉ repeatedEnds A B)
    {a b x y : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hx : x ∈ C) (hy : y ∈ C)
    (h : a + x = b + y) : a = b ∧ x = y := by
  have impossible {i j u v : ℕ} (hi : i ∈ A) (hj : j ∈ A) (hu : u ∈ C) (hv : v ∈ C)
      (hij : i < j) (he : i + u = j + v) : False := by
    have hg : u - v ∈ gaps A := by
      refine mem_image.mpr ⟨(i, j), mem_filter.mpr ⟨mk_mem_product hi hj, hij⟩, ?_⟩
      change j - i = u - v
      omega
    apply hclean hu
    exact mem_image.mpr ⟨(v, u),
      mem_filter.mpr ⟨mk_mem_product (hC hv) (hC hu), show v < u by omega, hg⟩, rfl⟩
  rcases lt_trichotomy a b with hab | hab | hab
  · exact (impossible ha hb hx hy hab h).elim
  · omega
  · exact (impossible hb ha hy hx hab h.symm).elim

private theorem sidon_union {A B C : Finset ℕ} {N : ℕ}
    (hA : Sidon A) (hB : Sidon B) (ha : ∀ ⦃a⦄, a ∈ A → a ≤ N)
    (hb : ∀ ⦃x⦄, x ∈ B → 2 * N < x) (hC : C ⊆ B)
    (hclean : ∀ ⦃x⦄, x ∈ C → x ∉ repeatedEnds A B)
    (hfree : ∀ ⦃a x y z⦄, a ∈ A → x ∈ C → y ∈ C → z ∈ C → x + y ≠ z + a) :
    Sidon (A ∪ C) := by
  have split_mem {x : ℕ} (hx : x ∈ A ∪ C) : (x ∈ A ∧ x ≤ N) ∨ (x ∈ C ∧ 2 * N < x) := by
    rcases mem_union.mp hx with hx | hx
    · exact Or.inl ⟨hx, ha hx⟩
    · exact Or.inr ⟨hx, hb (hC hx)⟩
  intro x y z w hx hy hz hw h
  rcases split_mem hx with ⟨hx, hx'⟩ | ⟨hx, hx'⟩ <;>
    rcases split_mem hy with ⟨hy, hy'⟩ | ⟨hy, hy'⟩ <;>
    rcases split_mem hz with ⟨hz, hz'⟩ | ⟨hz, hz'⟩ <;>
    rcases split_mem hw with ⟨hw, hw'⟩ | ⟨hw, hw'⟩ <;> try omega
  · exact hA hx hy hz hw h
  · exact Or.inl (mixed_unique hC hclean hx hz hy hw h)
  · exact Or.inr (mixed_unique hC hclean hx hw hy hz (by omega))
  · exact (hfree hx hz hw hy (by omega)).elim
  · exact Or.inr (mixed_unique hC hclean hy hz hx hw (by omega)).symm
  · exact Or.inl (mixed_unique hC hclean hy hw hx hz (by omega)).symm
  · exact (hfree hy hz hw hx (by omega)).elim
  · exact (hfree hz hx hy hw (by omega)).elim
  · exact (hfree hw hx hy hz h).elim
  · exact hB (hC hx) (hC hy) (hC hz) (hC hw) h

/-- Any conflict cover gives a finite Sidon extension with the exact prefix.
Only one further deletion per positive prefix difference can be necessary. -/
theorem extension_of_cover {A B D : Finset ℕ} {N M : ℕ}
    (hNM : N ≤ M) (hA : Sidon A) (hB : Sidon B)
    (ha : A ⊆ Icc 1 N) (hb : B ⊆ Ioc (2 * N) M) (hD : Covers A B D) :
    ∃ S : Finset ℕ, Sidon S ∧ S ⊆ Icc 1 M ∧ S ∩ Icc 1 N = A ∧
      S ⊆ A ∪ (B \ D) ∧ A.card + B.card ≤ S.card + D.card + A.card.choose 2 := by
  let C := (B \ D) \ repeatedEnds A B
  have keep {x} (hx : x ∈ C) : x ∈ B \ D := (mem_sdiff.mp hx).1
  have hC : C ⊆ B := fun _ hx => (mem_sdiff.mp (keep hx)).1
  have high {x} (hx : x ∈ C) := mem_Ioc.mp (hb (hC hx))
  have disj : Disjoint A C := by
    refine disjoint_left.mpr ?_
    intro x hxa hxc
    have := (mem_Icc.mp (ha hxa)).2
    have := (high hxc).1
    omega
  refine ⟨A ∪ C, ?_, ?_, ?_, ?_, ?_⟩
  · apply sidon_union (N := N) hA hB (fun _ hx => (mem_Icc.mp (ha hx)).2)
      (fun _ hx => (mem_Ioc.mp (hb hx)).1) hC (fun _ hx => (mem_sdiff.mp hx).2)
    intro a x y z ha' hx hy hz he
    rcases hD ha' (hC hx) (hC hy) (hC hz) he with h | h | h
    · exact (mem_sdiff.mp (keep hx)).2 h
    · exact (mem_sdiff.mp (keep hy)).2 h
    · exact (mem_sdiff.mp (keep hz)).2 h
  · intro x hx
    apply mem_Icc.mpr
    rcases mem_union.mp hx with hx | hx
    · have := mem_Icc.mp (ha hx)
      omega
    · have := high hx
      omega
  · ext x
    constructor
    · intro hx
      obtain ⟨hu, hi⟩ := mem_inter.mp hx
      rcases mem_union.mp hu with hu | hu
      · exact hu
      · have := (high hu).1
        have := (mem_Icc.mp hi).2
        omega
    · exact fun hx => mem_inter.mpr ⟨mem_union_left _ hx, ha hx⟩
  · intro x hx
    exact mem_union.mpr ((mem_union.mp hx).imp_right keep)
  · rw [card_union_of_disjoint disj]
    have h₁ := card_le_card_sdiff_add_card (s := B) (t := D)
    have h₂ : (B \ D).card ≤ C.card + (repeatedEnds A B).card :=
      card_le_card_sdiff_add_card
    have h₃ := repeatedEnds_card A hB
    omega

/-- For one representative per residue, modular equality already determines
the original pair. There is no restriction on the choice of representatives. -/
def SidonMod (L : ℕ) (B : Finset ℕ) : Prop :=
  ∀ ⦃x y z w : ℕ⦄, x ∈ B → y ∈ B → z ∈ B → w ∈ B → (x + y) % L = (z + w) % L →
    (x = z ∧ y = w) ∨ (x = w ∧ y = z)

/-- Use signed subtraction before reducing an ordered difference. -/
def residueDiff (L : ℕ) (p : ℕ × ℕ) : ℤ :=
  ((p.1 : ℤ) - p.2) % (L : ℤ)

/-- Distinct ordered differences certify modular Sidonicity of the representatives.
The count also rules out two representatives of the same residue. -/
theorem sidonMod_of_differences {L : ℕ} {B : Finset ℕ}
    (hd : (B.offDiag.image (residueDiff L)).card = B.card * B.card - B.card) :
    SidonMod L B := by
  have inj : Set.InjOn (residueDiff L) (B.offDiag : Set (ℕ × ℕ)) :=
    card_image_iff.mp (hd.trans (offDiag_card B).symm)
  have zero {u v : ℕ} (hu : u ∈ B) (hv : v ∈ B) (h : residueDiff L (u, v) = 0) : u = v := by
    by_contra ne
    have e : (u : ℤ) % (L : ℤ) = (v : ℤ) % (L : ℤ) :=
      Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr h
    have rev : residueDiff L (v, u) = 0 :=
      Int.emod_eq_emod_iff_emod_sub_eq_zero.mp e.symm
    have mem : (u, v) ∈ B.offDiag := mem_offDiag.mpr ⟨hu, hv, ne⟩
    have mem' : (v, u) ∈ B.offDiag := mem_offDiag.mpr ⟨hv, hu, Ne.symm ne⟩
    exact ne (congrArg Prod.fst (inj mem mem' (h.trans rev.symm)))
  intro x y z w hx hy hz hw h
  have eq : residueDiff L (x, z) = residueDiff L (w, y) := by
    change ((x : ℤ) - z) % L = ((w : ℤ) - y) % L
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,
      show (x : ℤ) - z - (w - y) = (x + y : ℤ) - (z + w) by omega,
      ← Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.natCast_add, ← Int.natCast_add,
      ← Int.natCast_emod, ← Int.natCast_emod, h]
  by_cases hxz : x = z
  · have eq' : residueDiff L (x, z) = 0 := by simp [residueDiff, hxz]
    exact Or.inl ⟨hxz, (zero hw hy (eq.symm.trans eq')).symm⟩
  have hwy : w ≠ y := by
    intro he
    exact hxz (zero hx hz (eq.trans (by simp [residueDiff, he])))
  have mx : (x, z) ∈ B.offDiag := mem_offDiag.mpr ⟨hx, hz, hxz⟩
  have mw : (w, y) ∈ B.offDiag := mem_offDiag.mpr ⟨hw, hy, hwy⟩
  have e := inj mx mw eq
  exact Or.inr ⟨congrArg Prod.fst e, (congrArg Prod.snd e).symm⟩

/-- Prefix marks that do not have a representative in the large block. -/
def external (L : ℕ) (A B : Finset ℕ) : Finset ℕ :=
  A.filter fun a => a % L ∉ B.image (fun x => x % L)

/-- Representatives of the prefix residues in the large block. -/
def anchors (L : ℕ) (A B : Finset ℕ) : Finset ℕ :=
  B.filter fun x => x % L ∈ A.image (fun a => a % L)

theorem anchors_card (A : Finset ℕ) {B : Finset ℕ} {L : ℕ} (hm : SidonMod L B) :
    (anchors L A B).card ≤ A.card := by
  calc
    (anchors L A B).card ≤ (A.image (fun a => a % L)).card := by
      apply card_le_card_of_injOn (fun x => x % L)
      · intro x hx
        exact (mem_filter.mp hx).2
      · intro x hx y hy he
        have hx' := (mem_filter.mp hx).1
        have hy' := (mem_filter.mp hy).1
        change x % L = y % L at he
        have hh : (x + x) % L = (y + x) % L := by
          rw [Nat.add_mod x x, Nat.add_mod y x, he]
        rcases hm hx' hx' hy' hx' hh with h | h
        · exact h.1
        · exact h.2
    _ ≤ A.card := card_image_le

/-- It suffices to cover external conflicts and remove the representatives
of prefix residues. This works with arbitrary choices of the conflict cover. -/
theorem cover_with_anchors {A B D : Finset ℕ} {L : ℕ} (hm : SidonMod L B)
    (hD : Covers (external L A B) B D) : Covers A B (D ∪ anchors L A B) := by
  intro a x y z ha hx hy hz he
  by_cases hu : a % L ∈ B.image (fun b => b % L)
  · obtain ⟨w, hw, hw'⟩ := mem_image.mp hu
    change w % L = a % L at hw'
    have hwa : w ∈ anchors L A B :=
      mem_filter.mpr ⟨hw, mem_image.mpr ⟨a, ha, hw'.symm⟩⟩
    have hh : (x + y) % L = (z + w) % L := by
      rw [he, Nat.add_mod z a, Nat.add_mod z w, hw']
    rcases hm hx hy hz hw hh with h | h
    · exact Or.inr (Or.inl (mem_union_right _ (h.2.symm ▸ hwa)))
    · exact Or.inl (mem_union_right _ (h.1.symm ▸ hwa))
  · rcases hD (mem_filter.mpr ⟨ha, hu⟩) hx hy hz he with h | h | h
    · exact Or.inl (mem_union_left _ h)
    · exact Or.inr (Or.inl (mem_union_left _ h))
    · exact Or.inr (Or.inr (mem_union_left _ h))

/-- An external conflict cover of cost d loses at most d + k + choose(k,2)
large marks in total, where k is the prefix size. -/
theorem modular_extension_of_cover {A B D : Finset ℕ} {N M L : ℕ}
    (hNM : N ≤ M) (hA : Sidon A) (hm : SidonMod L B)
    (ha : A ⊆ Icc 1 N) (hb : B ⊆ Ioc (2 * N) M)
    (hD : Covers (external L A B) B D) :
    ∃ S : Finset ℕ, Sidon S ∧ S ⊆ Icc 1 M ∧ S ∩ Icc 1 N = A ∧
      S ⊆ A ∪ (B \ D) ∧ B.card ≤ S.card + D.card + A.card.choose 2 := by
  have hB : Sidon B := by
    intro x y z w hx hy hz hw he
    exact hm hx hy hz hw (congrArg (fun s => s % L) he)
  obtain ⟨S, hs, hsm, hp, hi, hc⟩ :=
    extension_of_cover hNM hA hB ha hb (cover_with_anchors hm hD)
  refine ⟨S, hs, hsm, hp, ?_, ?_⟩
  · intro x hx
    rcases mem_union.mp (hi hx) with hx | hx
    · exact mem_union_left _ hx
    · obtain ⟨hxB, hxD⟩ := mem_sdiff.mp hx
      exact mem_union_right _ (mem_sdiff.mpr ⟨hxB, fun h => hxD (mem_union_left _ h)⟩)
  · have := anchors_card A hm
    have := card_union_le D (anchors L A B)
    omega

/-- The simultaneous deletion rule for all external marks. The error term
counts each deleted summand once, even if it is used at several marks. -/
theorem modular_extension {A B : Finset ℕ} {N M L : ℕ}
    (hNM : N ≤ M) (hA : Sidon A) (hm : SidonMod L B)
    (ha : A ⊆ Icc 1 N) (hb : B ⊆ Ioc (2 * N) M) :
    ∃ S : Finset ℕ, Sidon S ∧ S ⊆ Icc 1 M ∧ S ∩ Icc 1 N = A ∧
      B.card ≤ S.card + (smallerSummands (external L A B) B).card + A.card.choose 2 := by
  obtain ⟨S, hs, hsm, hp, _, hc⟩ :=
    modular_extension_of_cover hNM hA hm ha hb (smallerSummands_cover _ _)
  exact ⟨S, hs, hsm, hp, hc⟩

/-- If the result of one conflict is used as a summand of another, deleting
the shared mark covers both. The matching consists of the sources P and an
injective map to conflicts outside P. -/
theorem linked_cover {A B : Finset ℕ} {P : Finset Conflict} (mate : Conflict → Conflict)
    (hP : P ⊆ conflicts A B) (ht : ∀ c ∈ P, mate c ∈ conflicts A B \ P)
    (hi : Set.InjOn mate (P : Set Conflict))
    (hl : ∀ c ∈ P, c.2.2.1 = (mate c).1 ∨ c.2.2.1 = (mate c).2.1) :
    ∃ D : Finset ℕ, Covers A B D ∧ D.card + P.card ≤ (conflicts A B).card := by
  let R := P.image (fun c => c.2.2.1)
  let U := (conflicts A B \ P) \ P.image mate
  have shared {c} (hc : c ∈ P) : c.2.2.1 ∈ R :=
    mem_image_of_mem (fun c : Conflict => c.2.2.1) hc
  refine ⟨R ∪ U.image Prod.fst, ?_, ?_⟩
  · apply cover_ordered
    intro c hc
    by_cases h : c ∈ P
    · exact Or.inr (Or.inr (mem_union_left _ (shared h)))
    by_cases h' : c ∈ P.image mate
    · obtain ⟨d, hd, rfl⟩ := mem_image.mp h'
      rcases hl d hd with e | e
      · exact Or.inl (mem_union_left _ (e ▸ shared hd))
      · exact Or.inr (Or.inl (mem_union_left _ (e ▸ shared hd)))
    · have hu : c ∈ U := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hc, h⟩, h'⟩
      exact Or.inl (mem_union_right _ (mem_image_of_mem Prod.fst hu))
  · have hin : P.image mate ⊆ conflicts A B \ P := by
      intro c hc
      obtain ⟨d, hd, rfl⟩ := mem_image.mp hc
      exact ht d hd
    have hu : U.card + P.card = (conflicts A B \ P).card := by
      have hh := card_sdiff_add_card_eq_card hin
      rw [card_image_of_injOn hi] at hh
      exact hh
    have hp := card_sdiff_add_card_eq_card hP
    have hr : R.card ≤ P.card := card_image_le
    have hf : (U.image Prod.fst).card ≤ U.card := card_image_le
    have hh := card_union_le R (U.image Prod.fst)
    omega

/-- Each disjoint link saves one deletion in the bound for the full extension. -/
theorem modular_extension_of_links {A B : Finset ℕ} {N M L : ℕ}
    (hNM : N ≤ M) (hA : Sidon A) (hm : SidonMod L B)
    (ha : A ⊆ Icc 1 N) (hb : B ⊆ Ioc (2 * N) M)
    {P : Finset Conflict} (mate : Conflict → Conflict)
    (hP : P ⊆ conflicts (external L A B) B)
    (ht : ∀ c ∈ P, mate c ∈ conflicts (external L A B) B \ P)
    (hi : Set.InjOn mate (P : Set Conflict))
    (hl : ∀ c ∈ P, c.2.2.1 = (mate c).1 ∨ c.2.2.1 = (mate c).2.1) :
    ∃ S : Finset ℕ, Sidon S ∧ S ⊆ Icc 1 M ∧ S ∩ Icc 1 N = A ∧
      B.card + P.card ≤ S.card + (conflicts (external L A B) B).card + A.card.choose 2 := by
  obtain ⟨D, hD, hd⟩ := linked_cover mate hP ht hi hl
  obtain ⟨S, hs, hsm, hp, _, hc⟩ := modular_extension_of_cover hNM hA hm ha hb hD
  exact ⟨S, hs, hsm, hp, by omega⟩

end Erdos44

end
