import SharpFlowerResourcePoly
import SharpFlowerAnyCompactPolynomial
import SharpFlowerReversePreimage

noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files Paper7.NativeDfsControl.Routines
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages

local notation "🄿" => ResourcePoly.constant
local notation "🄻" => ResourcePoly.len
local infixl:65 " +ᵣ " => ResourcePoly.plus
local infixl:70 " *ᵣ " => ResourcePoly.times
local infixr:80 " ^ᵣ " => ResourcePoly.power

theorem AnyCompact.exists_poly :
    Nonempty (PolyRoutine AnyCompact AnyCompact.src AnyCompact.out) := by
  obtain ⟨Z,C,c,A,a,K,e,L,l,F,f,J,j,P,p,M,m,run_⟩ := AnyCompact.actual_poly
  let S:=🄻
  let B:=🄿 16 *ᵣ S
  let inner:=🄿 72 *ᵣ (B +ᵣ 🄿 1) +ᵣ 🄿 28 *ᵣ (🄿 A *ᵣ ((B +ᵣ 🄿 2) ^ᵣ a)) +ᵣ 🄿 64
  let cost:=🄿 C *ᵣ ((🄿 2 *ᵣ B +ᵣ 🄿 2) ^ᵣ c) +ᵣ
    🄿 K *ᵣ ((🄿 2 *ᵣ B +ᵣ 🄿 1) ^ᵣ e) +ᵣ (S +ᵣ 🄿 1) *ᵣ inner
  let price:=🄿 72 *ᵣ (B +ᵣ 🄿 1) +ᵣ 🄿 28 *ᵣ cost +ᵣ 🄿 64
  let fixed:=🄿 L *ᵣ ((🄿 2 *ᵣ B +ᵣ 🄿 1) ^ᵣ l)
  let all_:=🄿 P *ᵣ (S ^ᵣ p) +ᵣ 🄿 1 +ᵣ 🄿 M *ᵣ (S ^ᵣ m) +ᵣ 🄿 F *ᵣ ((S +ᵣ B) ^ᵣ f) +ᵣ
    fixed +ᵣ S *ᵣ price +ᵣ 🄿 J *ᵣ (S ^ᵣ j)
  exact ⟨⟨Z,all_,run_⟩⟩

theorem ReverseBitmap.preimage_poly (k : ℕ) :
    Nonempty (PolyRoutine (ReverseBitmap k) ReverseBitmap.compact (fun x=>x.rawRows.src)) := by
  obtain ⟨Z,o,A,a,K,e,C,c,run_⟩ := ReverseBitmap.actual_preimage k
  let S:=🄻
  let B:=🄿 4 *ᵣ S *ᵣ (S +ᵣ 🄿 1)
  let fixed:=🄿 K *ᵣ ((🄿 2 *ᵣ B +ᵣ 🄿 1) ^ᵣ e)
  let price:=🄿 72 *ᵣ (B +ᵣ 🄿 1) +ᵣ 🄿 28 *ᵣ (🄿 A *ᵣ ((B +ᵣ 🄿 2) ^ᵣ a)) +ᵣ 🄿 64
  let printCost:=🄿 C *ᵣ ((S +ᵣ B) ^ᵣ c)
  let cap:=printCost +ᵣ fixed +ᵣ S *ᵣ price
  refine ⟨⟨⟨Z,o⟩,cap,?_⟩⟩
  intro x
  obtain ⟨t,ht,W,hW,ret⟩:=run_ x
  have S1 : 1≤x.compact.length+1 := by omega
  let p := price.eval (x.compact.length+1)
  have priceGrows : p≤(x.compact.length+1)*p := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right p S1
  refine ⟨t,ht,W,?_,ret⟩
  have bigger := Nat.add_le_add_left priceGrows
    (printCost.eval (x.compact.length+1)+fixed.eval (x.compact.length+1))
  exact hW.trans bigger

/-- Measured bitmap-to-canonical-row preprocessing with one fixed ordinary
program for a given k. All rank aliases are read, then actually removed
on the physical normalizer. Runtime and entire head radius are polynomial
in the visible bitmap word. -/
theorem ReverseBitmap.compact_poly (k : ℕ) :
    Nonempty (PolyRoutine (ReverseBitmap k) ReverseBitmap.compact ReverseBitmap.output) := by
  obtain ⟨read⟩:=ReverseBitmap.preimage_poly k
  obtain ⟨normalize⟩:=AnyCompact.exists_poly
  let cap:=🄿 4 *ᵣ 🄻 *ᵣ (🄻 +ᵣ 🄿 1) +ᵣ 🄿 1
  have size : ∀ x : ReverseBitmap k, x.rawRows.src.length+1≤cap.eval (x.compact.length+1) := by
    intro x
    exact Nat.add_le_add_right (x.raw_size.trans x.size_budget) 1
  exact ⟨PolyRoutine.comp cap size read (normalize.reindex ReverseBitmap.rawRows)⟩

#print axioms ReverseBitmap.compact_poly
end ETHSharpOuter.SparseDfs.Flower
