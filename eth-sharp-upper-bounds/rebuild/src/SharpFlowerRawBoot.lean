import SharpFlowerTotalStream
import SharpFlowerOptimalNormalize

noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files Paper7.NativeDfsControl.Routines
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open Paper7.WordSimulation.MultiTape CounterCode.Stmt.Emitter
open Paper7.NativeDfsLeaf.MaskFile (mask)
open ETHSharpOuter.SparseDfs

/-- Raw literal-mask row-file ingress. Numerical M and initial fuel are
physically visible unary input fields in this module; deriving those fields
from a different external source ABI is not part of this endpoint. -/
structure RawBoot (k : ℕ) where
  vars : ℕ
  M : ℕ
  fuel : ℕ
  raw : List (Finset (Fin (2*vars)))

namespace RawBoot
variable {k : ℕ}
def header (x : RawBoot k) : Word := pair (tally x.vars) (tally x.M)
def input (x : RawBoot k) : Word := pair x.header (pair (tally x.fuel) (records x.raw))
def job (x : RawBoot k) : AnyCompact := ⟨2*x.vars,x.raw⟩
def middle (x : RawBoot k) : Word := pair x.job.out x.input
def bitmap (x : RawBoot k) : AnyBitmap k := ⟨2*x.vars,x.job.normal⟩
def end_ (x : RawBoot k) : Word :=
  stateFile x.header (pair (childFrame x.fuel x.bitmap.vector) []) (mask (x.vars+1) 0)

private theorem normalRequest (k : ℕ) : Prints (input (k:=k)) (fun x=>x.job.src) :=
  (snd_ (fun x : RawBoot k=>x.header) (fun x=>pair (tally x.fuel) (records x.raw))).second

private theorem bitmapRequest (k : ℕ) : Prints (middle (k:=k)) (fun x=>x.bitmap.input) := by
  let s := middle (k:=k)
  have state : Prints s input := snd_ _ _
  have vars : Prints s (fun x=>tally x.vars) := state.first.first
  have doubled : Prints s (fun x=>tally (2*x.vars)) := by
    apply (Files.term s (by decide : 1≤252) (fun x (_ : Fin 1)=>x.vars)
      (fun _=>vars) ((Term.var 0).plus (.var 0))).congr
    intro x
    simp [Term.plus,Term.eval,Bin.eval,Nat.two_mul]
  exact doubled.both (fst_ _ _)

private theorem finish (k : ℕ) : Prints
    (fun x : RawBoot k=>pair x.bitmap.vector x.middle) end_ := by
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

/-- Accounted, fixed ordinary ingress from a raw literal-mask file. The real
source normalization, all-rank bitmap and count/fuel state are all produced
on the same run without providing decoded compact rows or a stack. -/
theorem actual (k : ℕ) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ T W : RawBoot k→ℕ,
      ∀ x : RawBoot k, ∃ t≤T x,
        FileCall.Returns Z o (Fields.word x.input) (Fields.word x.end_) t (W x) := by
  obtain ⟨N,A,a,B,b,T,W,norm⟩ := AnyCompact.actual
  obtain ⟨D,C,c,E,e,_,_,L,R,_,emit⟩ := AnyBitmap.actual_total_bitmap k
  obtain ⟨P,p,G,g,normal⟩ := callback (normalRequest k) (copy (middle (k:=k))) N.device N.out
  obtain ⟨Q,q,H,h,bitmap_⟩ := callback (bitmapRequest k) (finish k) D.device D.out
  let nd (x : RawBoot k) := x.job.src.length+1
  let bd (x : RawBoot k) := x.bitmap.input.length+1
  let q₁ (x : RawBoot k) := G*(x.input.length+x.job.out.length+1)^g
  let q₂ (x : RawBoot k) := H*(x.middle.length+x.bitmap.vector.length+1)^h
  refine ⟨call P p Q,slot p q,
    fun x=>q₁ x+A*(nd x)^a+1+B*(nd x)^b+T x.job+1+q₂ x+C*(bd x)^c+1+E*(bd x)^e+L x.bitmap,
    fun x=>max (q₁ x+max (A*(nd x)^a) (B*(nd x)^b+W x.job))
      (q₂ x+max (C*(bd x)^c) (E*(bd x)^e+R x.bitmap)),?_⟩
  intro x
  obtain ⟨u,hu,X⟩ := norm x.job
  obtain ⟨v,hv,Y⟩ := normal x u _ X
  obtain ⟨u',hu',X'⟩ := emit x.bitmap
  obtain ⟨v',hv',Y'⟩ := bitmap_ x u' _ X'
  obtain ⟨s,hs,ret⟩ := FileCall.executed P p Q q _ _ _ v v' _ _ Y Y'
  refine ⟨s,?_,ret⟩
  change u≤A*(nd x)^a+1+B*(nd x)^b+T x.job at hu
  change v≤q₁ x+u at hv
  change u'≤C*(bd x)^c+1+E*(bd x)^e+L x.bitmap at hu'
  change v'≤q₂ x+u' at hv'
  change s≤q₁ x+A*(nd x)^a+1+B*(nd x)^b+T x.job+1+q₂ x+C*(bd x)^c+1+E*(bd x)^e+L x.bitmap
  omega

open Paper7.MainSparse in
theorem actual_source_rows (x : RawBoot k) :
    relabelRows x.bitmap.rows = minimal (relabelRows x.raw) := by
  by_cases last : x.raw=[]
  · have z : x.job.raw=[] := last
    simp [bitmap,AnyCompact.normal,z,relabelRows,last,Paper7.MainSparse.minimal]
  · have z : x.job.raw≠[] := last
    have hp : 0<x.raw.length := Nat.pos_of_ne_zero (fun zero=>last (List.length_eq_zero_iff.mp zero))
    simpa only [bitmap,AnyCompact.normal,dif_neg z] using relabel_minimal x.raw hp

#print axioms actual
#print axioms actual_source_rows
end RawBoot
end ETHSharpOuter.SparseDfs.Flower

