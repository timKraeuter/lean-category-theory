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

theorem identity_unique_left {X : C} (e : X ⟶ X)
    (h : ∀ {Y : C} (f : X ⟶ Y), e ≫ f = f) :
    e = 𝟙 X := by
  have he := h (𝟙 X)
  rw [Category.comp_id] at he
  exact he

theorem identity_unique_right {X : C} (e : X ⟶ X)
    (h : ∀ {Y : C} (f : Y ⟶ X), f ≫ e = f) :
    e = 𝟙 X := by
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
   refine {
    hom := hI.to J
    inv := hJ.to I
    hom_inv_id := by apply hI.hom_ext
    inv_hom_id := by apply hJ.hom_ext
  }

def terminal_objects_iso {I J : C}
 (hI : Limits.IsTerminal I)
 (hJ : Limits.IsTerminal J) : I ≅ J := by
   refine {
    hom := hJ.from I
    inv := hI.from J
    hom_inv_id := by apply hI.hom_ext
    inv_hom_id := by apply hJ.hom_ext
  }

end LeanCategoryTheory
