module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace LeanCategoryTheory

variable {C : Type u} [Category.{v} C]

def products_iso {A B : C}
  (P Q : BinaryFan A B) -- P.pt and Q.pt are two objects with projections to A and B
  (ProductP : IsLimit P) -- P is a product
  (ProductQ : IsLimit Q) -- Q is a product
  : P.pt ≅ Q.pt := by -- Need to show isomorphism between the two products
  -- The universal properties give u : P.pt ⟶ Q.pt and v : Q.pt ⟶ P.pt.
  let u := BinaryFan.IsLimit.lift ProductQ P.fst P.snd
  let v := BinaryFan.IsLimit.lift ProductP Q.fst Q.snd
  -- Construct an isomorphism by providing two morphisms and inverse laws.
  refine {
    hom := u
    inv := v
    -- Show that hom followed by inv is the identity on P.pt.
    hom_inv_id := by
      -- It is enough to compare the two morphisms after both projections of P.
      apply BinaryFan.IsLimit.hom_ext ProductP
      -- The product universal properties reduce each composite to P's projection.
      case h₁ =>
        calc
          (u ≫ v) ≫ P.fst = u ≫ (v ≫ P.fst) := by rw [Category.assoc]
          _ = u ≫ Q.fst := by simp only [v, BinaryFan.IsLimit.lift_fst]
          _ = P.fst := by simp only [u, BinaryFan.IsLimit.lift_fst]
          _ = 𝟙 P.pt ≫ P.fst := by rw [Category.id_comp]
      case h₂ =>
        calc
          (u ≫ v) ≫ P.snd = u ≫ (v ≫ P.snd) := by rw [Category.assoc]
          _ = u ≫ Q.snd := by simp only [v, BinaryFan.IsLimit.lift_snd]
          _ = P.snd := by simp only [u, BinaryFan.IsLimit.lift_snd]
          _ = 𝟙 P.pt ≫ P.snd := by rw [Category.id_comp]
    -- The reverse composite must also be the identity on Q.pt.
    inv_hom_id := by
      -- It is enough to compare the two morphisms after both projections of Q.
      apply BinaryFan.IsLimit.hom_ext ProductQ
      -- The same projection laws now reduce each composite to Q's projection.
      case h₁ =>
        calc
          (v ≫ u) ≫ Q.fst = v ≫ (u ≫ Q.fst) := by rw [Category.assoc]
          _ = v ≫ P.fst := by simp only [u, BinaryFan.IsLimit.lift_fst]
          _ = Q.fst := by simp only [v, BinaryFan.IsLimit.lift_fst]
          _ = 𝟙 Q.pt ≫ Q.fst := by rw [Category.id_comp]
      case h₂ =>
        calc
          (v ≫ u) ≫ Q.snd = v ≫ (u ≫ Q.snd) := by rw [Category.assoc]
          _ = v ≫ P.snd := by simp only [u, BinaryFan.IsLimit.lift_snd]
          _ = Q.snd := by simp only [v, BinaryFan.IsLimit.lift_snd]
          _ = 𝟙 Q.pt ≫ Q.snd := by rw [Category.id_comp]
  }

def sums_iso {A B : C}
  (P Q : BinaryCofan A B) -- P.pt and Q.pt are two objects with injections from A and B
  (SumP : IsColimit P) -- P is a sum
  (SumQ : IsColimit Q) -- Q is a sum
  : P.pt ≅ Q.pt := by -- Need to show isomorphism between the two sums
  -- The universal properties give u : P.pt ⟶ Q.pt and v : Q.pt ⟶ P.pt.
  let u := BinaryCofan.IsColimit.desc SumP Q.inl Q.inr
  let v := BinaryCofan.IsColimit.desc SumQ P.inl P.inr
  -- Construct an isomorphism by providing two morphisms and inverse laws.
  refine {
    hom := u
    inv := v
    -- Show that u followed by v is the identity on P.pt.
    hom_inv_id := by
      -- It is enough to compare each injection into P followed by the two morphisms.
      apply BinaryCofan.IsColimit.hom_ext SumP
      -- The coproduct universal properties reduce each composite to P's injection.
      case h₁ =>
        calc
          P.inl ≫ (u ≫ v) = (P.inl ≫ u) ≫ v := by rw [Category.assoc]
          _ = Q.inl ≫ v := by simp only [u, BinaryCofan.IsColimit.inl_desc]
          _ = P.inl := by simp only [v, BinaryCofan.IsColimit.inl_desc]
          _ = P.inl ≫ 𝟙 P.pt := by rw [Category.comp_id]
      case h₂ =>
        calc
          P.inr ≫ (u ≫ v) = (P.inr ≫ u) ≫ v := by rw [Category.assoc]
          _ = Q.inr ≫ v := by simp only [u, BinaryCofan.IsColimit.inr_desc]
          _ = P.inr := by simp only [v, BinaryCofan.IsColimit.inr_desc]
          _ = P.inr ≫ 𝟙 P.pt := by rw [Category.comp_id]
    -- Show that v followed by u is the identity on Q.pt.
    inv_hom_id := by
      -- Compare each injection into Q followed by the two morphisms.
      apply BinaryCofan.IsColimit.hom_ext SumQ
      -- The universal properties reduce each composite to Q's injection.
      case h₁ =>
        calc
          Q.inl ≫ (v ≫ u) = (Q.inl ≫ v) ≫ u := by rw [Category.assoc]
          _ = P.inl ≫ u := by simp only [v, BinaryCofan.IsColimit.inl_desc]
          _ = Q.inl := by simp only [u, BinaryCofan.IsColimit.inl_desc]
          _ = Q.inl ≫ 𝟙 Q.pt := by rw [Category.comp_id]
      case h₂ =>
        calc
          Q.inr ≫ (v ≫ u) = (Q.inr ≫ v) ≫ u := by rw [Category.assoc]
          _ = P.inr ≫ u := by simp only [v, BinaryCofan.IsColimit.inr_desc]
          _ = Q.inr := by simp only [u, BinaryCofan.IsColimit.inr_desc]
          _ = Q.inr ≫ 𝟙 Q.pt := by rw [Category.comp_id]
  }

def products_commute {A B : C}
  (P : BinaryFan A B) -- P.pt is an object with projections to A and B
  (Q : BinaryFan B A) -- Q.pt is an object with projections to B and A
  (ProductP : IsLimit P) -- P is a product
  (ProductQ : IsLimit Q) -- Q is a product
  : P.pt ≅ Q.pt := by -- Need to show isomorphism between the two products
  -- The universal properties give u : P.pt ⟶ Q.pt and v : Q.pt ⟶ P.pt.
  let u := BinaryFan.IsLimit.lift ProductQ P.snd P.fst
  let v := BinaryFan.IsLimit.lift ProductP Q.snd Q.fst
  -- Construct an isomorphism by providing two morphisms and inverse laws.
  refine {
    hom := u
    inv := v
    hom_inv_id := by
      -- It is enough to compare the two morphisms after both projections of P.
      apply BinaryFan.IsLimit.hom_ext ProductP
      case h₁ =>
        calc
          (u ≫ v) ≫ P.fst = u ≫ (v ≫ P.fst) := by rw [Category.assoc]
          _ = u ≫ Q.snd := by simp only [v, BinaryFan.IsLimit.lift_fst]
          _ = P.fst := by simp only [u, BinaryFan.IsLimit.lift_snd]
          _ = 𝟙 P.pt ≫ P.fst := by rw [Category.id_comp]
      case h₂ =>
        calc
          (u ≫ v) ≫ P.snd = u ≫ (v ≫ P.snd) := by rw [Category.assoc]
          _ = u ≫ Q.fst := by simp only [v, BinaryFan.IsLimit.lift_snd]
          _ = P.snd := by simp only [u, BinaryFan.IsLimit.lift_fst]
          _ = 𝟙 P.pt ≫ P.snd := by rw [Category.id_comp]
    inv_hom_id := by
      -- It is enough to compare the two morphisms after both projections of Q.
      apply BinaryFan.IsLimit.hom_ext ProductQ
      case h₁ =>
        calc
          (v ≫ u) ≫ Q.fst = v ≫ (u ≫ Q.fst) := by rw [Category.assoc]
          _ = v ≫ P.snd := by simp only [u, BinaryFan.IsLimit.lift_fst]
          _ = Q.fst := by simp only [v, BinaryFan.IsLimit.lift_snd]
          _ = 𝟙 Q.pt ≫ Q.fst := by rw [Category.id_comp]
      case h₂ =>
        calc
          (v ≫ u) ≫ Q.snd = v ≫ (u ≫ Q.snd) := by rw [Category.assoc]
          _ = v ≫ P.fst := by simp only [u, BinaryFan.IsLimit.lift_snd]
          _ = Q.snd := by simp only [v, BinaryFan.IsLimit.lift_fst]
          _ = 𝟙 Q.pt ≫ Q.snd := by rw [Category.id_comp]
  }

end LeanCategoryTheory
