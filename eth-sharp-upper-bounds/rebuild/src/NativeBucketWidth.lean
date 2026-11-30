import NativeBucket
import ActualPascal
import NativeRankIngress
import NativeRankGuards

namespace SharpETH.Compact.NativeBucket.Width
open Paper7 NativeBinary NativeDfsControl.Files FinitePrecision
open ReductionLanguages CircuitLanguages.Preparation
open ActualTrack

abbrev W := List Bool
structure WidthInput where
  p : Nat
  x : Word p

def WidthInput.src (a : WidthInput) := pair (tally a.p) (encode a.p a.x)

abbrev Site := WidthInput × Nat
def site (a : Site) := pair a.1.src (tally a.2)
def visit (a : WidthInput) (j : Nat) : W :=
  if j<a.p ∧ 2^j<a.x.val then [true] else []

def threshold (j : Nat) : W := List.replicate j false ++ [true]

theorem threshold_val (j : Nat) : lowNum (threshold j)=2^j := by
  induction j with
  | zero => decide
  | succ j ih =>
    simp only [threshold,List.replicate_succ,List.cons_append,lowNum,Bool.toNat_false,zero_add] at *
    rw [ih,pow_succ,Nat.mul_comm]

theorem visit_computes : Computes site (fun a=>visit a.1 a.2) := by
  let raw := copy site
  let p := fun a : Site=>a.1.p
  let X : Prints site (fun a=>tally (p a)) := raw.first.first
  let J : Prints site (fun a=>tally a.2) := raw.second
  have one : Prints site (fun _=>tally 1) := constant site [true]
  let ix := fun a : Site=>min a.2 (a.1.p-1)
  have ixP : Prints site (fun a=>tally (ix a)) :=
    ActualPascal.smaller J (ActualPascal.diff X one)
  let bits := fun a : Site=>if a.1.p=0 then [] else threshold (ix a)
  have bitsP : Prints site bits := by
    have zeros := ixP.then_ (substitute (fun a : Site=>tally (ix a)) (fun _=>[false]))
    have t : Prints site (fun a=>threshold (ix a)) := by
      apply (zeros.append (constant site [true])).congr
      intro a
      rw [←List.map_eq_flatMap,List.map_const']
      simp [threshold,tally]
    apply (X.ifEmpty (constant site []) t).congr
    intro a
    simp [bits,p,tally]
  have size (a : Site) : (bits a).length≤p a := by
    by_cases h : a.1.p=0
    · simp [bits,h,p]
    · simp [bits,h,p,threshold,ix]
      omega
  have encoded := NativeRankIngress.pad_printed X bitsP size
  let job := fun a : Site=>NativeRankGuards.Job.mk (p a) (lowNum (bits a)) a.1.x
  have test := (X.both (encoded.both raw.first.second)).then_ (NativeRankGuards.less_printed.reindex job)
  have box := ActualPascal.diff J (ActualPascal.diff X one)
  have no := test.then_ (substitute (fun a : Site=>(job a).less) (fun b=>if b then [true] else []))
  apply (X.ifEmpty (constant site []) (box.ifEmpty no (constant site []))).computes.congr
  intro a
  change (if (tally (p a)).length=0 then [] else
    if (tally (a.2-(p a-1))).length=0 then
      (job a).less.flatMap (fun b=>if b then [true] else []) else []) = visit a.1 a.2
  have val := NativeRankIngress.widened_value _ _ (size a)
  by_cases h : a.1.p=0
  · simp [p,h,visit,tally]
  by_cases g : a.2<a.1.p
  · have e : ix a=a.2 := min_eq_left (by dsimp [p] at *;omega)
    have k : a.2-(p a-1)=0 := by dsimp [p] at *;omega
    rw [show (job a).less=[decide (lowNum (bits a)<a.1.x.val)] from congrArg
      (fun y=>[decide (y<a.1.x.val)]) val]
    simp only [bits,h,if_false,e,threshold_val,visit,g,true_and,tally,List.length_replicate,p,k,if_true]
    by_cases x:2^a.2<a.1.x.val <;> simp [x]
  · have k : a.2-(p a-1)≠0 := by dsimp [p] at *;omega
    simp [p,h,visit,g,tally,show a.2-(a.1.p-1)≠0 from k]

theorem width_computes : Computes WidthInput.src (fun a=>tally (Nat.clog 2 a.x.val)) := by
  let loop := gather WidthInput.src WidthInput.p visit visit_computes
  let before : Prints WidthInput.src (fun a=>limitInput a.p a.src) :=
    (copy WidthInput.src).first.both (copy WidthInput.src)
  apply (before.computes.then_ loop).congr
  intro a
  let d := Nat.clog 2 a.x.val
  have hd : d≤a.p := (Nat.clog_le_iff_le_pow (by decide)).mpr a.x.val_lt.le
  have acc (j : Nat) (hj : j≤a.p+1) : gathered visit a j=tally (min d j) := by
    induction j with
    | zero => simp [gathered,tally]
    | succ j ih =>
      rw [gathered,List.range_succ,List.flatMap_append,List.flatMap_singleton]
      change gathered visit a j ++ visit a j = _
      rw [ih (by omega)]
      by_cases yes : j<d
      · have g : j<a.p := by omega
        have b := (Nat.lt_clog_iff_pow_lt (by decide)).mp yes
        simp only [visit,g,b,and_self,if_true,min_eq_right yes.le,
          min_eq_right (Nat.succ_le_iff.mpr yes),tally,List.replicate_succ']
      · have b : ¬2^j<a.x.val := fun x=>yes ((Nat.lt_clog_iff_pow_lt (by decide)).mpr x)
        simp [visit,b,min_eq_left (Nat.le_of_not_gt yes),
          min_eq_left (Nat.le_succ_of_le (Nat.le_of_not_gt yes))]
  simpa only [min_eq_left (Nat.le_succ_of_le hd)] using acc (a.p+1) le_rfl

#print axioms threshold_val
#print axioms visit_computes
#print axioms width_computes
end SharpETH.Compact.NativeBucket.Width
