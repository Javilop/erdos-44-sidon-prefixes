module
public import Extension
public section

/- The explicit public statements are independent of proof bodies. -/
set_option autoImplicit false
open Finset Erdos44
namespace Interfaces

theorem smallerSummands_card (A B : Finset ℕ) :
    (smallerSummands A B).card ≤ (conflicts A B).card :=
  Erdos44.smallerSummands_card A B

theorem smallerSummands_cover (A B : Finset ℕ) : Covers A B (smallerSummands A B) :=
  Erdos44.smallerSummands_cover A B

theorem repeatedEnds_card (A : Finset ℕ) {B : Finset ℕ} (hB : Sidon B) :
    (repeatedEnds A B).card ≤ A.card.choose 2 :=
  Erdos44.repeatedEnds_card A hB

theorem extension_of_cover {A B D : Finset ℕ} {N M : ℕ}
    (hNM : N ≤ M) (hA : Sidon A) (hB : Sidon B)
    (ha : A ⊆ Icc 1 N) (hb : B ⊆ Ioc (2 * N) M) (hD : Covers A B D) :
    ∃ S : Finset ℕ, Sidon S ∧ S ⊆ Icc 1 M ∧ S ∩ Icc 1 N = A ∧
      S ⊆ A ∪ (B \ D) ∧ A.card + B.card ≤ S.card + D.card + A.card.choose 2 :=
  Erdos44.extension_of_cover hNM hA hB ha hb hD

theorem sidonMod_of_differences {L : ℕ} {B : Finset ℕ}
    (hd : (B.offDiag.image (residueDiff L)).card = B.card * B.card - B.card) :
    SidonMod L B :=
  Erdos44.sidonMod_of_differences hd

theorem anchors_card (A : Finset ℕ) {B : Finset ℕ} {L : ℕ} (hm : SidonMod L B) :
    (anchors L A B).card ≤ A.card :=
  Erdos44.anchors_card A hm

theorem cover_with_anchors {A B D : Finset ℕ} {L : ℕ} (hm : SidonMod L B)
    (hD : Covers (external L A B) B D) : Covers A B (D ∪ anchors L A B) :=
  Erdos44.cover_with_anchors hm hD

theorem modular_extension_of_cover {A B D : Finset ℕ} {N M L : ℕ}
    (hNM : N ≤ M) (hA : Sidon A) (hm : SidonMod L B)
    (ha : A ⊆ Icc 1 N) (hb : B ⊆ Ioc (2 * N) M)
    (hD : Covers (external L A B) B D) :
    ∃ S : Finset ℕ, Sidon S ∧ S ⊆ Icc 1 M ∧ S ∩ Icc 1 N = A ∧
      S ⊆ A ∪ (B \ D) ∧ B.card ≤ S.card + D.card + A.card.choose 2 :=
  Erdos44.modular_extension_of_cover hNM hA hm ha hb hD

theorem modular_extension {A B : Finset ℕ} {N M L : ℕ}
    (hNM : N ≤ M) (hA : Sidon A) (hm : SidonMod L B)
    (ha : A ⊆ Icc 1 N) (hb : B ⊆ Ioc (2 * N) M) :
    ∃ S : Finset ℕ, Sidon S ∧ S ⊆ Icc 1 M ∧ S ∩ Icc 1 N = A ∧
      B.card ≤ S.card + (smallerSummands (external L A B) B).card + A.card.choose 2 :=
  Erdos44.modular_extension hNM hA hm ha hb

theorem linked_cover {A B : Finset ℕ} {P : Finset Conflict} (mate : Conflict → Conflict)
    (hP : P ⊆ conflicts A B) (ht : ∀ c ∈ P, mate c ∈ conflicts A B \ P)
    (hi : Set.InjOn mate (P : Set Conflict))
    (hl : ∀ c ∈ P, c.2.2.1 = (mate c).1 ∨ c.2.2.1 = (mate c).2.1) :
    ∃ D : Finset ℕ, Covers A B D ∧ D.card + P.card ≤ (conflicts A B).card :=
  Erdos44.linked_cover mate hP ht hi hl

theorem modular_extension_of_links {A B : Finset ℕ} {N M L : ℕ}
    (hNM : N ≤ M) (hA : Sidon A) (hm : SidonMod L B)
    (ha : A ⊆ Icc 1 N) (hb : B ⊆ Ioc (2 * N) M)
    {P : Finset Conflict} (mate : Conflict → Conflict)
    (hP : P ⊆ conflicts (external L A B) B)
    (ht : ∀ c ∈ P, mate c ∈ conflicts (external L A B) B \ P)
    (hi : Set.InjOn mate (P : Set Conflict))
    (hl : ∀ c ∈ P, c.2.2.1 = (mate c).1 ∨ c.2.2.1 = (mate c).2.1) :
    ∃ S : Finset ℕ, Sidon S ∧ S ⊆ Icc 1 M ∧ S ∩ Icc 1 N = A ∧
      B.card + P.card ≤ S.card + (conflicts (external L A B) B).card + A.card.choose 2 :=
  Erdos44.modular_extension_of_links hNM hA hm ha hb mate hP ht hi hl

end Interfaces

#print axioms Erdos44.smallerSummands_card
#print axioms Erdos44.smallerSummands_cover
#print axioms Erdos44.repeatedEnds_card
#print axioms Erdos44.extension_of_cover
#print axioms Erdos44.sidonMod_of_differences
#print axioms Erdos44.anchors_card
#print axioms Erdos44.cover_with_anchors
#print axioms Erdos44.modular_extension_of_cover
#print axioms Erdos44.modular_extension
#print axioms Erdos44.linked_cover
#print axioms Erdos44.modular_extension_of_links
