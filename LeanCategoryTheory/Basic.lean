module

public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

public section

open CategoryTheory

universe v u

namespace LeanCategoryTheory

variable {C : Type u} [Category.{v} C]

theorem compose_identities {X Y : C} (f : X ⟶ Y) :
    (𝟙 X) ≫ f ≫ (𝟙 Y) = f := by
  simp

theorem mono_composition {X Y Z : C}
    (f : X ⟶ Y)
    (g: Y ⟶ Z)
    (Monof : Mono f)
    (Monog : Mono g) :
    Mono (f ≫ g) := by
  constructor
  intro W a b h
  -- Work backwards: reduce a = b to equality after composing with f, then g.
  apply Monof.right_cancellation
  apply Monog.right_cancellation
  simpa only [Category.assoc] using h

theorem epi_composition {X Y Z : C}
    (f : X ⟶ Y)
    (g: Y ⟶ Z)
    (Epif : Epi f)
    (Epig : Epi g) :
    Epi (f ≫ g) := by
  constructor
  intro W a b h
  -- For epimorphisms, cancel on the left; tactics work backwards from the goal.
  apply Epig.left_cancellation
  apply Epif.left_cancellation
  simpa only [Category.assoc] using h

theorem iso_composition {X Y Z : C}
    (f : X ⟶ Y)
    (g: Y ⟶ Z)
    [IsIso f]
    [IsIso g] :
    IsIso (f ≫ g) := by
  constructor
  -- To return from Z to X, undo g first, then f.
  use inv g ≫ inv f
  -- Prove both composites with the proposed inverse are identities.
  constructor
  case h.left =>
    rw [Category.assoc]
    rw [← Category.assoc g (inv g) (inv f)]
    rw [IsIso.hom_inv_id g]
    rw [Category.id_comp]
    rw [IsIso.hom_inv_id f]
  case h.right =>
    rw [Category.assoc]
    rw [← Category.assoc (inv f) f g]
    rw [IsIso.inv_hom_id f]
    rw [Category.id_comp]
    rw [IsIso.inv_hom_id g]

theorem every_iso_is_mono {X Y : C}
    (f : X ⟶ Y)
    [IsIso f]:
    Mono f := by
  constructor
  intro W g h equality
  -- Append f and its inverse, then use equality to replace g with h.
  calc
    g = g ≫ 𝟙 X := by rw [Category.comp_id]
    _ = g ≫ (f ≫ inv f) := by rw [IsIso.hom_inv_id f]
    _ = (g ≫ f) ≫ inv f := by rw [Category.assoc]
    _ = (h ≫ f) ≫ inv f := by rw [equality]
    _ = h ≫ (f ≫ inv f) := by rw [Category.assoc]
    _ = h ≫ 𝟙 X := by rw [IsIso.hom_inv_id f]
    _ = h := by rw [Category.comp_id]

theorem every_iso_is_epi {X Y : C}
    (f : X ⟶ Y)
    [IsIso f]:
    Epi f := by
  constructor
  intro W g h equality
  -- Prepend the inverse of f and f, then use equality to replace g with h.
  calc
    g = 𝟙 Y ≫ g := by rw [Category.id_comp]
    _ = (inv f ≫ f) ≫ g := by rw [IsIso.inv_hom_id f]
    _ = inv f ≫ (f ≫ g) := by rw [Category.assoc]
    _ = inv f ≫ (f ≫ h) := by rw [equality]
    _ = (inv f ≫ f) ≫ h := by rw [← Category.assoc]
    _ = 𝟙 Y ≫ h := by rw [IsIso.inv_hom_id f]
    _ = h := by rw [Category.id_comp]

theorem identity_unique_left {X : C} (e : X ⟶ X)
    (h : ∀ {Y : C} (f : X ⟶ Y), e ≫ f = f) :
    e = 𝟙 X := by
  -- Apply the assumed identity property to the identity morphism itself.
  have he := h (𝟙 X)
  rw [Category.comp_id] at he
  exact he

theorem identity_unique_right {X : C} (e : X ⟶ X)
    (h : ∀ {Y : C} (f : Y ⟶ X), f ≫ e = f) :
    e = 𝟙 X := by
  -- The identity morphism is one of the morphisms covered by h.
  have he := h (𝟙 X)
  rw [Category.id_comp] at he
  exact he

theorem identity_unique_right2 {X : C} (e : X ⟶ X)
    (h : ∀ {Y : C} (f : Y ⟶ X), f ≫ e = f) :
    e = 𝟙 X := by
  calc
    e = 𝟙 X ≫ e := by rw [Category.id_comp]
    _ = 𝟙 X := h (𝟙 X)

theorem inverse_unique {X Y : C}
    (f : X ⟶ Y) (g h : Y ⟶ X)
    (hg : f ≫ g = 𝟙 X) (hh : h ≫ f = 𝟙 Y) :
    g = h := by
  -- Insert h ≫ f, then regroup to use f ≫ g = 𝟙 X.
  calc
    g = 𝟙 Y ≫ g := by rw [Category.id_comp]
    _ = (h ≫ f) ≫ g := by rw [hh]
    _ = h ≫ (f ≫ g) := by rw [Category.assoc]
    _ = h ≫ 𝟙 X := by rw [hg]
    _ = h := by rw [Category.comp_id]

theorem inverse_of_composite {X Y Z : C}
    (f : X ⟶ Y) (g : Y ⟶ Z)
    (f_inv : Y ⟶ X) (g_inv : Z ⟶ Y)
    (hf : f ≫ f_inv = 𝟙 X) (hf_inv : f_inv ≫ f = 𝟙 Y)
    (hg : g ≫ g_inv = 𝟙 Y) (hg_inv : g_inv ≫ g = 𝟙 Z) :
    (f ≫ g) ≫ (g_inv ≫ f_inv) = 𝟙 X ∧
      (g_inv ≫ f_inv) ≫ (f ≫ g) = 𝟙 Z := by
  -- Check the forward and reverse composites separately.
  constructor
  · calc
      (f ≫ g) ≫ (g_inv ≫ f_inv) =
          f ≫ ((g ≫ g_inv) ≫ f_inv) := by
        rw [Category.assoc, ← Category.assoc g g_inv f_inv]
      _ = f ≫ (𝟙 Y ≫ f_inv) := by rw [hg]
      _ = f ≫ f_inv := by rw [Category.id_comp]
      _ = 𝟙 X := by rw [hf]
  · calc
      (g_inv ≫ f_inv) ≫ (f ≫ g) =
          g_inv ≫ ((f_inv ≫ f) ≫ g) := by
        rw [Category.assoc, ← Category.assoc f_inv f g]
      _ = g_inv ≫ (𝟙 Y ≫ g) := by rw [hf_inv]
      _ = g_inv ≫ g := by rw [Category.id_comp]
      _ = 𝟙 Z := by rw [hg_inv]

def initial_objects_iso {I J : C}
 (hI : Limits.IsInitial I)
 (hJ : Limits.IsInitial J) : I ≅ J := by
   -- Initiality provides the maps and makes their endomorphism composites unique.
   refine {
    hom := hI.to J
    inv := hJ.to I
    hom_inv_id := by apply hI.hom_ext
    inv_hom_id := by apply hJ.hom_ext
  }

def terminal_objects_iso {I J : C}
 (hI : Limits.IsTerminal I)
 (hJ : Limits.IsTerminal J) : I ≅ J := by
   -- Terminality provides the maps and makes their endomorphism composites unique.
   refine {
    hom := hJ.from I
    inv := hI.from J
    hom_inv_id := by apply hI.hom_ext
    inv_hom_id := by apply hJ.hom_ext
  }

end LeanCategoryTheory
