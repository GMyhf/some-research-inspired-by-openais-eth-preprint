import SharpFlowerNormalizeForkResource
import SharpFlowerChildResource
import SharpFlowerStreamFork

noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open ETHSharpOuter.SparseDfs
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

namespace NormalizeChildren
theorem result_bound (x : NormalizeChildren) : x.output.length≤4*(x.input.length+1) := by
  have l : (records (x.a.acc x.a.rows.length)).length≤(records x.left).length := by
    rw [records_len,records_len]
    exact Nat.mul_le_mul_right _ (x.a.acc_len_le x.a.rows.length)
  have r : (records (x.b.acc x.b.rows.length)).length≤(records x.right).length := by
    rw [records_len,records_len]
    exact Nat.mul_le_mul_right _ (x.b.acc_len_le x.b.rows.length)
  simp only [output,input,childFrame,pair_length,tally,List.length_replicate]
  omega
end NormalizeChildren

namespace WinnerRaw
variable {k : ℕ}

private theorem header_bound (x : WinnerRaw k) :
    x.childExport.header.length≤4*(x.input.length+1) := by
  have h := x.source_fields.1
  change 2*x.data.request.vars≤x.input.length+1 at h
  have m : x.w.x.M≤x.input.length+1 := by
    unfold input WinnerBranch.report
    rw [if_pos x.yes]
    simp only [ScanInput.body,pair_length,tally,List.length_replicate]
    omega
  change (pair (tally x.data.request.vars) (tally x.w.x.M)).length≤_
  simp only [pair_length,tally,List.length_replicate]
  omega

theorem export_len (x : WinnerRaw k) :
    let S:=x.input.length+1
    x.childExport.output.length≤16*S+3*(2*S+1)^k+8 := by
  intro S
  have h := x.header_bound
  change x.childExport.header.length≤4*S at h
  have f : x.childExport.fuel≤S := x.positive_fuel_bound.trans (Nat.le_succ _)
  have q : x.childExport.vars≤S := by
    have z := x.source_fields.1
    change 2*x.childExport.vars≤S at z
    omega
  have a : x.childExport.a.vector.length≤(2*S+1)^k := by
    rw [x.childExport.a.len]
    exact Nat.pow_le_pow_left (by change 2*x.childExport.vars+1≤_;omega) _
  have b : x.childExport.b.vector.length≤(2*S+1)^k := by
    rw [x.childExport.b.len]
    exact Nat.pow_le_pow_left (by change 2*x.childExport.vars+1≤_;omega) _
  simp only [ChildCodec.output,childFrame,pair_length,tally,List.length_replicate]
  omega

/-- Winner report to full branch child bitmap pair in one ordinary
polynomial run, with the original exact unary scale and both retained
residual fuel fields. -/
theorem export_poly (k : ℕ) :
    Nonempty (PolyRoutine (WinnerRaw k) WinnerRaw.input (fun x=>x.childExport.output)) := by
  obtain ⟨N⟩:=WinnerRaw.normalized_poly k
  obtain ⟨B⟩:=ChildCodec.exists_poly k
  let C := fun x : WinnerRaw k=>x.childExport
  let inter := fun x : WinnerRaw k=>pair x.children.output x.input
  let S:=🄻
  let raw:=🄿 2 *ᵣ S +ᵣ 🄿 16 *ᵣ (🄿 4 *ᵣ S +ᵣ S *ᵣ (🄿 2 *ᵣ S +ᵣ 🄿 1)) +ᵣ 🄿 2
  let normBound:=🄿 4 *ᵣ raw
  have normalized_sz (x : WinnerRaw k) : x.children.output.length≤normBound.eval (x.input.length+1) := by
    exact x.children.result_bound.trans
      (Nat.mul_le_mul_left _ (x.norm_req_bound.trans x.raw_word_bound))
  obtain ⟨F⟩:=PolyRoutine.of_callback (copy (input (k:=k))) (copy inter) N S normBound
    (fun _=>le_rfl) normalized_sz
  obtain ⟨P⟩:=PolyRoutine.of_prints (positive_header k)
  let G:=🄿 2 *ᵣ normBound +ᵣ S +ᵣ 🄿 1
  have bridge (x : WinnerRaw k) : (inter x).length+1≤G.eval (x.input.length+1) := by
    have n := normalized_sz x
    change (pair x.children.output x.input).length+1≤
      2*normBound.eval (x.input.length+1)+(x.input.length+1)+1
    rw [pair_length]
    omega
  let cap:=🄿 10 *ᵣ S
  have next (x : WinnerRaw k) : x.childExport.input.length+1≤cap.eval ((inter x).length+1) := by
    have a := x.header_bound
    change (pair x.childExport.header x.children.output).length+1≤10*((inter x).length+1)
    simp only [inter,pair_length]
    omega
  let RR := PolyRoutine.comp cap next P (B.reindex C)
  exact ⟨PolyRoutine.comp G bridge F RR⟩

end WinnerRaw

namespace StreamFork
theorem exists_poly (k : ℕ) :
    Nonempty (PolyRoutine (StreamFork k) StreamFork.input StreamFork.output) := by
  obtain ⟨S⟩:=WinnerRaw.export_poly k
  let q:=fun x : StreamFork k=>x.raw
  let s:=fun x : StreamFork k=>pair x.raw.childExport.output x.input
  have all_ : Prints s (fun x=>x.raw.childExport.output) := fst_ _ _
  have old : Prints s input := snd_ _ _
  have post : Prints s output :=
    ((all_.second.first.both (all_.second.second.both (all_.first.both old.second))).tag false)
  have pre : Prints (input (k:=k)) (fun x=>x.raw.input) :=
    fst_ (fun x : StreamFork k=>x.raw.input) (fun x=>pair x.rest x.total)
  let L:=🄻
  let bound:=🄿 16 *ᵣ L +ᵣ 🄿 3 *ᵣ ((🄿 2 *ᵣ L +ᵣ 🄿 1) ^ᵣ k) +ᵣ 🄿 8
  have sz (x : StreamFork k) : x.raw.input.length+1≤x.input.length+1 := by
    simp only [input,pair_length]
    omega
  have out (x : StreamFork k) : x.raw.childExport.output.length≤bound.eval (x.input.length+1) :=
    x.raw.export_len.trans (bound.mono (sz x))
  exact PolyRoutine.of_callback pre post (S.reindex q) .len bound sz out

#print axioms exists_poly
end StreamFork
end ETHSharpOuter.SparseDfs.Flower
