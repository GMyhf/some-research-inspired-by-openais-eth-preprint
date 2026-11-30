import SharpFlowerCompactResource
import SharpFlowerBitmapTotalPolynomial
import SharpFlowerCleanBootBudget

noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files Paper7.NativeDfsControl.Routines
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open Paper7.NativeDfsLeaf.MaskFile (mask)
open Paper7.WordSimulation.MultiTape CounterCode.Stmt.Emitter

local notation "🄿" => ResourcePoly.constant
local notation "🄻" => ResourcePoly.len
local infixl:65 " +ᵣ " => ResourcePoly.plus
local infixl:70 " *ᵣ " => ResourcePoly.times
local infixr:80 " ^ᵣ " => ResourcePoly.power

private theorem pair_length (x y : Word) : (pair x y).length=2*x.length+y.length+1 := by
  change (Fields.unary x.length++(x++y)).length=_
  rw [List.length_append,List.length_append,ResidueSegments.unary_length]
  omega

theorem AnyBitmap.exists_poly (k : ℕ) :
    Nonempty (PolyRoutine (AnyBitmap k) AnyBitmap.input AnyBitmap.vector) := by
  obtain ⟨Z,A,a,K,e,C,c,P,p,L,l,J,u,B,b,F,f,M,m,run_⟩:=AnyBitmap.total_poly k
  let S:=🄻
  let Q:=S ^ᵣ k
  let R:=🄿 16 *ᵣ (Q +ᵣ 🄿 2 *ᵣ S +ᵣ 🄿 1)
  let inner:=🄿 72 *ᵣ (R +ᵣ 🄿 1) +ᵣ 🄿 28 *ᵣ (🄿 A *ᵣ ((R +ᵣ 🄿 2) ^ᵣ a)) +ᵣ 🄿 64
  let lane:=🄿 C *ᵣ ((🄿 2 *ᵣ R +ᵣ 🄿 1) ^ᵣ c) +ᵣ
    🄿 K *ᵣ ((🄿 2 *ᵣ R +ᵣ 🄿 1) ^ᵣ e) +ᵣ (S +ᵣ 🄿 1) *ᵣ inner
  let one:=🄿 P *ᵣ ((R +ᵣ 🄿 3) ^ᵣ p) +ᵣ lane
  let price:=🄿 72 *ᵣ (R +ᵣ 🄿 1) +ᵣ 🄿 28 *ᵣ one +ᵣ 🄿 64
  let fixed:=🄿 L *ᵣ ((🄿 2 *ᵣ R +ᵣ 🄿 1) ^ᵣ l)
  let post:=🄿 J *ᵣ ((🄿 2 *ᵣ R +ᵣ 🄿 1) ^ᵣ u)
  exact ⟨⟨Z,🄿 B *ᵣ (S ^ᵣ b) +ᵣ 🄿 1 +ᵣ 🄿 F *ᵣ (S ^ᵣ f) +ᵣ post +ᵣ fixed +ᵣ Q *ᵣ price +ᵣ 🄿 M *ᵣ (S ^ᵣ m),run_⟩⟩

theorem BareRaw.exists_clean_poly :
    Nonempty (PolyRoutine BareRaw BareRaw.input (fun x=>x.clean_.input)) := by
  obtain ⟨Z,A,a,K,e,B,b,C,c,J,j,P,p,U,u,run_⟩:=CleanBoot.actual_filter_poly
  let S:=🄻
  let R:=🄿 3 *ᵣ S
  let inner:=🄿 72 *ᵣ (R +ᵣ 🄿 1) +ᵣ 🄿 28 *ᵣ (🄿 A *ᵣ ((R +ᵣ 🄿 2) ^ᵣ a)) +ᵣ 🄿 64
  let clock:=🄿 B *ᵣ (S ^ᵣ b) +ᵣ 🄿 K *ᵣ ((🄿 6 *ᵣ S +ᵣ 🄿 1) ^ᵣ e) +ᵣ
    S *ᵣ inner +ᵣ 🄿 C *ᵣ ((R +ᵣ 🄿 1) ^ᵣ c) +ᵣ 🄿 2
  exact ⟨⟨Z,🄿 P *ᵣ (S ^ᵣ p) +ᵣ 🄿 1 +ᵣ 🄿 U *ᵣ (S ^ᵣ u) +ᵣ clock +ᵣ 🄿 J *ᵣ (S ^ᵣ j),run_⟩⟩

theorem BareRaw.clean_size (x : BareRaw) : x.clean_.input.length≤x.input.length := by
  have m : x.clean_.rows.length≤x.rows.length := by
    change (((x.rows.take x.rows.length).filter x.keptRow).reverse).length≤_
    rw [List.length_reverse,List.take_length]
    exact List.length_filter_le _ _
  have j : (records x.clean_.rows).length≤(records x.rows).length := by
    rw [records_len,records_len]
    exact Nat.mul_le_mul_right (2*(2*x.vars)+1) m
  change (pair (tally x.vars) (records x.clean_.rows)).length≤(pair (tally x.vars) (records x.rows)).length
  rw [pair_length,pair_length]
  omega

namespace RawBoot

variable {k : ℕ}
private theorem normal_request (k : ℕ) : Prints (input (k:=k)) (fun x=>x.job.src) :=
  (snd_ (fun x : RawBoot k=>x.header) (fun x=>pair (tally x.fuel) (records x.raw))).second

private theorem bitmap_request (k : ℕ) : Prints (middle (k:=k)) (fun x=>x.bitmap.input) := by
  let s := middle (k:=k)
  have state : Prints s input := snd_ _ _
  have vars : Prints s (fun x=>tally x.vars) := state.first.first
  have doubled : Prints s (fun x=>tally (2*x.vars)) := by
    apply (Files.term s (by decide : 1≤252) (fun x (_ : Fin 1)=>x.vars)
      (fun _=>vars) ((Term.var 0).plus (.var 0))).congr
    intro x
    simp [Term.plus,Term.eval,Bin.eval,Nat.two_mul]
  exact doubled.both (fst_ _ _)

private theorem finalize (k : ℕ) :
    Prints (fun x : RawBoot k=>pair x.bitmap.vector x.middle) end_ := by
  let s := fun x : RawBoot k=>pair x.bitmap.vector x.middle
  have bits_ : Prints s (fun x=>x.bitmap.vector) := fst_ _ _
  have orig : Prints s input := (snd_ (fun x : RawBoot k=>x.bitmap.vector) middle).second
  let ul (x : RawBoot k) := tally (x.vars+1)
  have nl : Prints s ul := by
    apply (orig.first.first.append (constant s [true])).congr
    intro x
    simp [ul,tally,List.replicate_succ']
  have zero : Prints s (fun x=>mask (x.vars+1) 0) := by
    apply (nl.then_ (substitute ul (fun _=>[false]))).congr
    intro x
    rw [←List.map_eq_flatMap]
    simp [ul,tally,mask,Paper7.NativeBinary.low_zero]
  exact orig.first.both (((orig.second.first.both bits_).both (constant s [])).both zero)

theorem norm_len (x : RawBoot k) :
    x.job.out.length≤(records x.raw).length := by
  have j := x.job.normal_len_le
  change (records x.job.normal).length≤_
  rw [records_len,records_len]
  exact Nat.mul_le_mul_right (2*(2*x.vars)+1) j

theorem header_fields (x : RawBoot k) :
    x.vars≤x.input.length ∧ x.fuel≤x.input.length ∧
      (records x.raw).length≤x.input.length := by
  simp only [input,header,pair_length,tally,List.length_replicate]
  omega

/-- One same-run boot with polynomial time and actual all-head radius,
from the literal-mask formula together with its unary scale/fuel header.
The bare-input schedule producer is a separate earlier physical stage. -/
theorem exists_poly (k : ℕ) :
    Nonempty (PolyRoutine (RawBoot k) RawBoot.input RawBoot.end_) := by
  obtain ⟨N⟩:=AnyCompact.exists_poly
  obtain ⟨B⟩:=AnyBitmap.exists_poly k
  let u:=fun x : RawBoot k=>x.job
  let v:=fun x : RawBoot k=>x.bitmap
  have q₁ (x : RawBoot k) : x.job.src.length+1≤ResourcePoly.eval (x.input.length+1) .len := by
    exact Nat.add_le_add_right x.header_fields.2.2 1
  have a₁ (x : RawBoot k) : x.job.out.length≤ResourcePoly.eval (x.input.length+1) .len :=
    x.norm_len.trans (x.header_fields.2.2.trans (Nat.le_succ _))
  obtain ⟨Y⟩:=PolyRoutine.of_callback (normal_request k) (copy (middle (k:=k)))
    (N.reindex u) 🄻 🄻 q₁ a₁
  let S:=🄻
  let bound:=🄿 8 *ᵣ S
  let cap:=(🄿 4 *ᵣ S) ^ᵣ k
  have q₂ (x : RawBoot k) : x.bitmap.input.length+1≤bound.eval (x.middle.length+1) := by
    have h := x.header_fields.1
    have j : x.input.length≤x.middle.length := by
      simp only [middle,pair_length]
      omega
    change (pair (tally (2*x.vars)) x.job.out).length+1≤8*(x.middle.length+1)
    simp only [pair_length,tally,List.length_replicate,middle]
    omega
  have a₂ (x : RawBoot k) : x.bitmap.vector.length≤cap.eval (x.middle.length+1) := by
    have h := x.header_fields.1
    have j : x.input.length≤x.middle.length := by
      simp only [middle,pair_length]
      omega
    rw [x.bitmap.len]
    change (2*x.vars+1)^k≤(4*(x.middle.length+1))^k
    exact Nat.pow_le_pow_left (by omega) k
  obtain ⟨Z⟩:=PolyRoutine.of_callback (bitmap_request k) (finalize k) (B.reindex v) bound cap q₂ a₂
  let max_:=🄿 4 *ᵣ S
  have sz (x : RawBoot k) : x.middle.length+1≤max_.eval (x.input.length+1) := by
    have a:=a₁ x
    change x.job.out.length≤x.input.length+1 at a
    change (pair x.job.out x.input).length+1≤4*(x.input.length+1)
    rw [pair_length]
    omega
  exact ⟨PolyRoutine.comp max_ sz Y Z⟩

#print axioms exists_poly
end RawBoot

namespace BareRaw

/-- The actual header/fuel producer's word growth, using the sharp
schedule throughout. Numerical bounds do not rely on an external
unary schedule or decoded candidate lists. -/
theorem schedule_frame_bound (k : ℕ) (x : BareRaw) :
    let S:=x.input.length+1
    let A:=(2:ℕ)^(ETHSharpOuter.ThinSparse.safetyExponent k+2)
    let D:=4*k*(3*A)^k
    (x.boot k).input.length+1≤5*S+2*A*S^2+2*D*S^(2*k+1)+5 := by
  intro S A D
  have n : x.vars+1≤S := by
    unfold S BareRaw.input
    simp only [pair_length,tally,List.length_replicate]
    omega
  have body : (records x.rows).length≤S := by
    unfold S BareRaw.input
    simp only [pair_length]
    omega
  have cap : ETHSharpOuter.sourceScale x.vars ≤ x.vars := by
    unfold ETHSharpOuter.sourceScale
    exact (Nat.clog_le_iff_le_pow (by decide : 1<2)).2 (Nat.lt_two_pow_self (n:=x.vars)).le
  have scl : ETHSharpOuter.sourceScale x.vars+1≤S := Nat.add_le_add_right cap 1 |>.trans n
  have m : x.M k≤A*S^2 := (ETHSharpOuter.source_parameter_bound k x.vars).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left scl 2))
  have q : Paper7.MainSparse.depthConstant k (x.M k)≤D*S^(2*k) :=
    (ETHSharpOuter.source_depth_bound k x.vars).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left scl (2*k)))
  have f : x.fuel k≤D*S^(2*k+1) := by
    unfold fuel
    rw [pow_succ,←Nat.mul_assoc]
    exact Nat.mul_le_mul q (Nat.le_of_succ_le n)
  simp only [boot,RawBoot.input,RawBoot.header,pair_length,tally,List.length_replicate,
    Nat.mul_assoc 2 A, Nat.mul_assoc 2 D]
  omega

set_option maxHeartbeats 1200000 in
/-- Complete polynomial measured stack boot at the actual bare literal
row ABI: true taut filter, sharp schedule, minimal clauses, and full
radix root bitmap are generated by one sequential ordinary run. -/
theorem exists_full_poly (k : ℕ) :
    Nonempty (PolyRoutine BareRaw BareRaw.input (fun x=>(x.clean_.boot k).end_)) := by
  obtain ⟨clean⟩:=BareRaw.exists_clean_poly
  obtain ⟨schedule⟩:=PolyRoutine.of_prints (BareRaw.actual_schedule k)
  obtain ⟨execute⟩:=RawBoot.exists_poly k
  let A:=(2:ℕ)^(ETHSharpOuter.ThinSparse.safetyExponent k+2)
  let D:=4*k*(3*A)^k
  let S:=🄻
  let cap:=🄿 5 *ᵣ S +ᵣ 🄿 (2*A) *ᵣ (S ^ᵣ 2) +ᵣ 🄿 (2*D) *ᵣ (S ^ᵣ (2*k+1)) +ᵣ 🄿 5
  have h (x : BareRaw) : (x.boot k).input.length+1≤cap.eval (x.input.length+1) :=
    x.schedule_frame_bound k
  let boot:=PolyRoutine.comp cap h schedule (execute.reindex (fun x : BareRaw=>x.boot k))
  exact ⟨PolyRoutine.comp .len (fun x : BareRaw=>Nat.add_le_add_right x.clean_size 1)
    clean (boot.reindex BareRaw.clean_)⟩

#print axioms exists_full_poly
end BareRaw
end ETHSharpOuter.SparseDfs.Flower
