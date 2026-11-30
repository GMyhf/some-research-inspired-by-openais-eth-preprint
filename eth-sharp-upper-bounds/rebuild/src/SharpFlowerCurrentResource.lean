import SharpFlowerCompactResource
import SharpFlowerPreparedPolynomial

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

namespace CurrentCodec
variable {k : ℕ}

private theorem zero_tag (k : ℕ) :
    Prints (input (k:=k)) (fun x=>decide (x.fuel=0)::x.input) := by
  let s:=input (k:=k)
  have raw : Prints s (fun x=>pair x.frame x.tail_) := snd_ _ _
  have bit : Prints s (fun x=>[decide (x.fuel=0)]) := by
    apply (raw.first.first.ifEmpty (constant s [true]) (constant s [false])).congr
    intro x
    by_cases h:x.fuel=0 <;> simp [tally,h]
  exact bit.append (copy s)

theorem request_bound (x : CurrentCodec k) :
    x.request.compact.length+1≤x.input.length+1 := by
  simp only [request,ReverseBitmap.compact,input,header,frame,pair_length,tally,List.length_replicate]
  omega

theorem reply_bound (x : CurrentCodec k) :
    x.request.output.length≤4*(x.input.length+1)*(x.input.length+2) := by
  have small : x.request.output.length≤x.request.rawRows.src.length := by
    have r := x.request.rawRows.normal_len_le
    change (records x.request.rawRows.normal).length≤(records x.request.rawRows.raw).length
    rw [records_len,records_len]
    exact Nat.mul_le_mul_right _ r
  have h := x.request_bound
  have p : 4*(x.request.compact.length+1)*(x.request.compact.length+2)≤
      4*(x.input.length+1)*(x.input.length+2) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ h) (by omega)
  exact small.trans (x.request.raw_size.trans (x.request.size_budget.trans p))

/-- Bounded ordinary current-frame decoding with zero-fuel bypass. The
positive path physically reverse-scans the aliases and deduplicates them. -/
theorem exists_ingress_poly (k : ℕ) :
    Nonempty (PolyRoutine (CurrentCodec k) CurrentCodec.input CurrentCodec.prepared) := by
  obtain ⟨R⟩:=ReverseBitmap.compact_poly k
  let big:=🄿 4 *ᵣ 🄻 *ᵣ (🄻 +ᵣ 🄿 1)
  have a (x : CurrentCodec k) : x.request.output.length≤big.eval (x.input.length+1) := x.reply_bound
  obtain ⟨active⟩:=PolyRoutine.of_callback (request_printer k) (reply_printer k)
    (R.reindex CurrentCodec.request) .len big (fun x=>x.request_bound) a
  obtain ⟨inactive⟩:=PolyRoutine.of_prints
    ((constant (input (k:=k)) [false]).both (copy input))
  let t := fun x : CurrentCodec k=>decide (x.fuel=0)
  let pos := {x : CurrentCodec k // t x=false}
  let zero := {x : CurrentCodec k // t x=true}
  let go := active.reindex (Subtype.val : pos→CurrentCodec k)
  let stop := inactive.reindex (Subtype.val : zero→CurrentCodec k)
  have eqpos : (fun x : pos => pair [true] (pair x.val.header (pair x.val.compactFrame x.val.tail_))) =
      (fun x : pos=>x.val.prepared) := by
    funext x
    have h : x.val.fuel≠0 := of_decide_eq_false x.prop
    simp [prepared,h]
  have eqzero : (fun x : zero=>pair [false] x.val.input) = (fun x : zero=>x.val.prepared) := by
    funext x
    have h : x.val.fuel=0 := of_decide_eq_true x.prop
    simp [prepared,h]
  have y : PolyRoutine zero (fun x=>x.val.input) (fun x=>x.val.prepared) := eqzero ▸ stop
  have n : PolyRoutine pos (fun x=>x.val.input) (fun x=>x.val.prepared) := eqpos ▸ go
  exact PolyRoutine.of_marked t (zero_tag k) y n

end CurrentCodec

theorem PreparedRank.exists_poly (k : ℕ) :
    Nonempty (PolyRoutine (PreparedRank k) (fun x=>x.current.prepared) (fun x=>x.winner.report)) := by
  obtain ⟨Z,o,A,a,K,e,B,b,C,c,P,p,go⟩:=PreparedRank.actual_classify_poly k
  let S:=🄻
  let U:=🄿 24 *ᵣ S +ᵣ 🄿 2 *ᵣ (S ^ᵣ k)
  let N:=🄿 (k+1) *ᵣ (U ^ᵣ k)
  let D:=🄿 64 *ᵣ (U +ᵣ N +ᵣ 🄿 k +ᵣ 🄿 ((k+1)*(k+1)) +ᵣ 🄿 10)
  let F:=🄿 K *ᵣ ((🄿 2 *ᵣ D +ᵣ 🄿 1) ^ᵣ e)
  let price:=🄿 72 *ᵣ (D +ᵣ 🄿 1) +ᵣ 🄿 28 *ᵣ (🄿 A *ᵣ ((🄿 8 *ᵣ D) ^ᵣ a)) +ᵣ 🄿 64
  let front:=🄿 P *ᵣ (S ^ᵣ p)
  let boot:=🄿 B *ᵣ (U ^ᵣ b)
  let report:=🄿 C *ᵣ ((U +ᵣ D) ^ᵣ c)
  let cap:=front +ᵣ report +ᵣ boot +ᵣ F +ᵣ N *ᵣ price +ᵣ 🄿 2
  refine ⟨⟨⟨Z,o⟩,cap,?_⟩⟩
  intro x
  let l := x.current.prepared.length+1
  have l0 : 1≤l := by unfold l;omega
  have u0 : 1≤U.eval l := by
    change 1≤24*l+2*l^k
    omega
  have n0 : 1≤N.eval l := by
    change 1≤(k+1)*(U.eval l)^k
    exact Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos u0)
  have ge : price.eval l≤N.eval l *price.eval l := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (price.eval l) n0
  obtain ⟨t,ht,W,hW,rt⟩:=go x
  refine ⟨t,ht,W,?_,rt⟩
  have p := Nat.add_le_add_left ge (front.eval l+report.eval l+boot.eval l+F.eval l)
  exact hW.trans (p.trans (Nat.le_add_right _ _))

#print axioms CurrentCodec.exists_ingress_poly
#print axioms PreparedRank.exists_poly
end ETHSharpOuter.SparseDfs.Flower
