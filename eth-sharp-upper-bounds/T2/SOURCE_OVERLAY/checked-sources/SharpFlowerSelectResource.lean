import SharpFlowerCurrentResource
import SharpFlowerStreamChoice

noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files Paper7.NativeDfsControl.Routines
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

theorem WinnerBranch.report_len {k : ℕ} (x : WinnerBranch k) :
    x.report.length≤4*(x.source.length+1)+2*k+8 := by
  unfold report
  by_cases h:x.branch
  · rw [if_pos h]
    have a := (x.branch_sound h).2.1
    have n : x.x.n≤x.x.body.length := by
      unfold ScanInput.body
      simp only [pair_length,tally,List.length_replicate]
      omega
    simp only [source,pair_length,tally,List.length_replicate,bits,List.length_ofFn,List.length_singleton,hearth]
    omega
  · rw [if_neg h]
    simp only [pair_length,List.length_singleton,List.length_nil]
    omega

namespace StreamChoice
variable {k : ℕ}

theorem payload_input (x : StreamChoice k) :
    x.x.current.input.length≤x.source.length := by
  unfold CurrentCodec.input
  rw [x.tailFit]
  change (pair x.x.current.header (pair x.x.current.frame (pair x.rest (Paper7.NativeDfsLeaf.MaskFile.mask x.addition.width x.addition.old)))).length≤
    (false::stateFile x.x.current.header (pair x.x.current.frame x.rest)
      (Paper7.NativeDfsLeaf.MaskFile.mask x.addition.width x.addition.old)).length
  simp only [stateFile,pair_length,List.length_cons]
  omega

theorem prepared_payload (x : StreamChoice k) :
    let L:=x.source.length+1
    x.x.current.prepared.length≤16*(L+4*L*(L+1)) := by
  intro L
  have len := x.payload_input
  have pos := x.x.fuel_pos.ne'
  have ra := x.x.current.reply_bound
  have b : 4*(x.x.current.input.length+1)*(x.x.current.input.length+2)≤4*L*(L+1) := by
    have h : x.x.current.input.length+1≤L := by unfold L;omega
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h) (by omega)
  have row := ra.trans b
  unfold CurrentCodec.prepared
  rw [if_neg pos]
  simp only [CurrentCodec.compactFrame,pair_length,tally,List.length_replicate,List.length_singleton]
  have size : x.x.current.input.length=2*x.x.current.header.length+2*(2*x.x.current.fuel+x.x.current.bitmap.length+1)+x.x.current.tail_.length+2 := by
    simp only [CurrentCodec.input,CurrentCodec.frame,pair_length,tally,List.length_replicate]
    omega
  rw [size] at len
  have l : 1≤L := by unfold L;omega
  omega

/-- Both bounded positive decoding and numerical classification, with
original current stack/count words precisely retained. -/
theorem select_poly (k : ℕ) :
    Nonempty (PolyRoutine (StreamChoice k) StreamChoice.source StreamChoice.joined) := by
  obtain ⟨D⟩:=CurrentCodec.exists_ingress_poly k
  obtain ⟨E⟩:=PreparedRank.exists_poly k
  let I := fun x : StreamChoice k=>x.x.current
  let K := fun x : StreamChoice k=>x.x
  let S:=🄻
  let prep:=🄿 16 *ᵣ (S +ᵣ 🄿 4 *ᵣ S *ᵣ (S +ᵣ 🄿 1))
  let middle:=fun x : StreamChoice k=>pair x.x.current.prepared x.source
  have fromS (x : StreamChoice k) : x.x.current.input.length+1≤S.eval (x.source.length+1) :=
    Nat.add_le_add_right x.payload_input 1
  obtain ⟨A⟩ := PolyRoutine.of_callback (source_extract k) (copy middle)
    (D.reindex I) S prep fromS (fun x=>x.prepared_payload)
  let r := fun x : StreamChoice k=>x.x.winner.report
  have send : Prints middle (fun x=>x.x.current.prepared) :=
    fst_ (fun x : StreamChoice k=>x.x.current.prepared) source
  have get : Prints (fun x=>pair (r x) (middle x)) joined :=
    (fst_ r middle).both (snd_ r middle).second
  let U:=🄿 24 *ᵣ S +ᵣ 🄿 2 *ᵣ (S ^ᵣ k)
  let out:=🄿 4 *ᵣ U +ᵣ 🄿 (2*k+8)
  have s₂ (x : StreamChoice k) : x.x.current.prepared.length+1≤S.eval ((middle x).length+1) := by
    change x.x.current.prepared.length+1≤(pair x.x.current.prepared x.source).length+1
    rw [pair_length]
    omega
  have r₂ (x : StreamChoice k) : (r x).length≤out.eval ((middle x).length+1) := by
    apply x.x.winner.report_len.trans
    have f:=x.x.request_len
    have t:=s₂ x
    change x.x.current.prepared.length+1≤(middle x).length+1 at t
    have pow := Nat.pow_le_pow_left t k
    change 4*(x.x.winner.source.length+1)+2*k+8≤
      4*(24*((middle x).length+1)+2*((middle x).length+1)^k)+(2*k+8)
    omega
  obtain ⟨B⟩:=PolyRoutine.of_callback send get (E.reindex K) S out s₂ r₂
  let grew := 🄿 2 *ᵣ prep +ᵣ S +ᵣ 🄿 1
  have len (x : StreamChoice k) : (middle x).length+1≤grew.eval (x.source.length+1) := by
    have q := x.prepared_payload
    change (pair x.x.current.prepared x.source).length+1≤
      2*(16*((x.source.length+1)+4*(x.source.length+1)*(x.source.length+1+1)))+(x.source.length+1)+1
    rw [pair_length]
    omega
  exact ⟨PolyRoutine.comp grew len A B⟩

#print axioms select_poly
end StreamChoice
end ETHSharpOuter.SparseDfs.Flower
