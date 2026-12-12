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

end LeanCategoryTheory
