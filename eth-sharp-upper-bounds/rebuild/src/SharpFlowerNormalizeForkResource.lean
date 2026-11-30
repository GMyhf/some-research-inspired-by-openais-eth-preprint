import SharpFlowerNormalizeChildrenResource
import SharpFlowerWinnerResource
import SharpFlowerNormalizedPackets

noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages

local notation "🄿" => ResourcePoly.constant
local notation "🄻" => ResourcePoly.len
local infixl:65 " +ᵣ " => ResourcePoly.plus
local infixl:70 " *ᵣ " => ResourcePoly.times
local infixr:80 " ^ᵣ " => ResourcePoly.power

private theorem pair_length (x y : Word) : (pair x y).length=2*x.length+y.length+1 := by
  change (Fields.unary x.length++(x++y)).length=_
  rw [List.length_append,List.length_append,ResidueSegments.unary_length]
  omega

namespace WinnerRaw
variable {k : ℕ}

theorem positive_fuel_bound (x : WinnerRaw k) : x.w.fuel-1≤x.input.length := by
  unfold input WinnerBranch.report
  rw [if_pos x.yes]
  simp only [pair_length,tally,List.length_replicate]
  omega

theorem raw_word_bound (x : WinnerRaw k) :
    let L:=x.input.length+1
    x.output.length+1≤2*L+16*(4*L+L*(2*L+1))+2 := by
  intro L
  have q := x.collector_bound
  have r := (x.data.scan.state_bound x.data.scan.rows.length).trans q
  have f := x.positive_fuel_bound
  simp only [output,pair_length,tally,List.length_replicate]
  change (x.data.scan.state x.data.scan.rows.length).length≤16*(4*L+L*(2*L+1)) at r
  have limited : x.w.fuel-1≤L := f.trans (Nat.le_succ _)
  omega

theorem exists_join_poly (k : ℕ) :
    Nonempty (PolyRoutine (WinnerRaw k) WinnerRaw.input WinnerRaw.output) := by
  obtain ⟨Z,o,C,c,B,b,A,a,K,e,go⟩:=actual_join_poly k
  let L:=🄻
  let R:=🄿 16 *ᵣ (🄿 4 *ᵣ L +ᵣ L *ᵣ (🄿 2 *ᵣ L +ᵣ 🄿 1))
  let P:=🄿 C *ᵣ ((L +ᵣ R) ^ᵣ c)
  let Q:=🄿 B *ᵣ ((🄿 12 *ᵣ L) ^ᵣ b)
  let F:=🄿 K *ᵣ ((🄿 2 *ᵣ R +ᵣ 🄿 1) ^ᵣ e)
  let price:=🄿 72 *ᵣ (R +ᵣ 🄿 1) +ᵣ 🄿 28 *ᵣ (🄿 A *ᵣ ((R +ᵣ 🄿 2) ^ᵣ a)) +ᵣ 🄿 64
  let cap:=P +ᵣ Q +ᵣ 🄿 1 +ᵣ F +ᵣ L *ᵣ price
  refine ⟨⟨⟨Z,o⟩,cap,?_⟩⟩
  intro x
  obtain ⟨t,ht,W,hW,ret⟩:=go x
  let S:=x.input.length+1
  have pos : 1≤S := by unfold S;omega
  have h : price.eval S≤S*price.eval S := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (price.eval S) pos
  refine ⟨t,ht,W,?_,ret⟩
  change W≤P.eval S+Q.eval S+F.eval S+price.eval S at hW
  change W≤P.eval S+Q.eval S+1+F.eval S+S*price.eval S
  omega

theorem norm_req_bound (x : WinnerRaw k) :
    x.children.input.length+1≤x.output.length+1 := by
  simp only [children,NormalizeChildren.input,output,RawScan.state,rawState,pair_length]
  omega

/-- Actual branch seed and raw scans followed by both exact native
minimalizations and two residual-fuel compact packets. -/
theorem normalized_poly (k : ℕ) :
    Nonempty (PolyRoutine (WinnerRaw k) WinnerRaw.input (fun x=>x.children.output)) := by
  obtain ⟨R⟩:=WinnerRaw.exists_join_poly k
  obtain ⟨P⟩:=PolyRoutine.of_prints (normalized_reader k)
  obtain ⟨N⟩:=NormalizeChildren.exists_poly
  let L:=🄻
  let cap:=🄿 2 *ᵣ L +ᵣ 🄿 16 *ᵣ (🄿 4 *ᵣ L +ᵣ L *ᵣ (🄿 2 *ᵣ L +ᵣ 🄿 1)) +ᵣ 🄿 2
  let tail:=PolyRoutine.comp .len (fun x=>x.norm_req_bound) P (N.reindex WinnerRaw.children)
  exact ⟨PolyRoutine.comp cap (fun x=>x.raw_word_bound) R tail⟩

#print axioms normalized_poly
end WinnerRaw
end ETHSharpOuter.SparseDfs.Flower
