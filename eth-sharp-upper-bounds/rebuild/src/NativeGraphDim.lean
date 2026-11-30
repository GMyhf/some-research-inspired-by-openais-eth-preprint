import NativeBucketWidth
import TrackOrdinal
import Paper7.NativePublicBinaryFiles

namespace SharpETH.Compact.NativeBucket.Width
open Paper7 NativeBinary FinitePrecision NativeDfsControl.Files
open ReductionLanguages CircuitLanguages.Preparation
open ActualTrack

theorem clog_size (v : Nat) : Nat.clog 2 (v+1)=v.size := by
  apply Nat.le_antisymm
  · exact (Nat.clog_le_iff_le_pow (by decide)).mpr
      (Nat.succ_le_of_lt (Nat.size_le.mp le_rfl))
  · exact Nat.size_le.mpr (Nat.lt_of_succ_le (Nat.le_pow_clog (by decide) (v+1)))

def dimension (v : Nat) : WidthInput :=
  ⟨v+2,((v+1 : Nat) : Word (v+2))⟩

theorem reads_dimension : Computes tally (fun j=>tally j.size) := by
  let r := copy tally
  let g := fun j : Nat=>(j+2,j+1)
  let m := r.successor.successor
  have ord : Prints tally (fun j=> ordinalSource (g j)) := m.both r.successor
  have bits := ord.then_ (prints_ordinal.reindex g)
  have input : Prints tally (fun v=>(dimension v).src) := m.both bits
  apply (input.computes.then_ (width_computes.reindex dimension)).congr
  intro v
  have z : (dimension v).x.val=v+1 := by
    unfold dimension
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt]
    exact (Nat.lt_two_pow_self (n:=v+1)).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  change tally (Nat.clog 2 (dimension v).x.val)=tally v.size
  rw [z,clog_size]

structure EdgeGroup where
  J : Nat
  g : Fin J
  h : Fin J
  r : Nat

def EdgeGroup.src (a : EdgeGroup) := pair (tally a.J)
  (pair (tally a.g.val) (pair (tally a.h.val) (tally a.r)))

def EdgeGroup.record (a : EdgeGroup) :=
  CircuitEncoding.Code.field a.J.size a.g.val ++
    (CircuitEncoding.Code.field a.J.size a.h.val ++ [false,false])

def EdgeGroup.bytes (a : EdgeGroup) := (List.replicate a.r a.record).flatten

theorem record_bytes : Computes EdgeGroup.src EdgeGroup.record := by
  let p := copy EdgeGroup.src
  let dims := fun a : EdgeGroup=>pair (tally a.J.size) (pair (tally a.g.val) (tally a.h.val))
  have D : Computes EdgeGroup.src (fun a=>tally a.J.size) :=
    p.first.computes.then_ (reads_dimension.reindex EdgeGroup.J)
  have request : Computes EdgeGroup.src dims :=
    D.both (p.second.first.both p.second.second.first).computes
  let q := copy dims
  have a : Prints dims (fun a=>CircuitEncoding.Code.field a.J.size a.g.val) :=
    NativePublicNumbers.binary_from dims (fun a=>a.J.size) (fun a=>a.g.val)
      (fun a=>a.g.isLt.trans (Nat.size_le.mp le_rfl)) q.first q.second.first
  have b : Prints dims (fun a=>CircuitEncoding.Code.field a.J.size a.h.val) :=
    NativePublicNumbers.binary_from dims (fun a=>a.J.size) (fun a=>a.h.val)
      (fun a=>a.h.isLt.trans (Nat.size_le.mp le_rfl)) q.first q.second.second
  exact request.then_ (a.append (b.append (constant dims [false,false]))).computes

def piece (a : EdgeGroup) (k : Nat) : List Bool := if k<a.r then a.record else []

theorem piece_bytes : Computes (fun s : EdgeGroup × Nat=>pair s.1.src (tally s.2))
    (fun s=>piece s.1 s.2) := by
  let src := fun s : EdgeGroup × Nat=>pair s.1.src (tally s.2)
  let p := copy src
  let Q := p.first.second.second.second
  have yes := p.first.computes.then_ (record_bytes.reindex Prod.fst)
  let dd := ActualPascal.diff Q p.second
  apply (SharpUpper.Canonical.Loop.Computes.selectEmpty dd.computes (constant src []).computes yes).congr
  intro s
  change (if (tally (s.1.r-s.2)).length=0 then [] else s.1.record)=piece s.1 s.2
  by_cases h:s.2<s.1.r
  · have q:s.1.r-s.2≠0 := by omega
    simp [piece,h,tally,q]
  · have q:s.1.r-s.2=0 := by omega
    simp [piece,h,tally,q]

theorem group_bytes : Computes EdgeGroup.src EdgeGroup.bytes := by
  let p := copy EdgeGroup.src
  let loop := gather EdgeGroup.src EdgeGroup.r piece piece_bytes
  apply ((p.second.second.second.both p).computes.then_ loop).congr
  intro a
  have e (n : Nat) : gathered piece a n=(List.replicate (min a.r n) a.record).flatten := by
    induction n with
    | zero => simp [gathered]
    | succ n ih =>
      rw [gathered,List.range_succ,List.flatMap_append,List.flatMap_singleton]
      change gathered piece a n++piece a n=_
      rw [ih]
      by_cases h:n<a.r
      · simp only [piece,h,if_true,min_eq_right h.le,min_eq_right (Nat.succ_le_iff.mpr h),
          List.replicate_succ',List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil]
      · simp [piece,h,min_eq_left (Nat.le_of_not_gt h),min_eq_left (Nat.le_succ_of_le (Nat.le_of_not_gt h))]
  simpa only [min_eq_left (Nat.le_succ _),EdgeGroup.bytes] using e (a.r+1)

#print axioms group_bytes
#print axioms record_bytes
#print axioms clog_size
#print axioms reads_dimension
end SharpETH.Compact.NativeBucket.Width