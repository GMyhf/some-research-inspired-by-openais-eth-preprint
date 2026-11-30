import Paper7.WilliamsTableauEvaluator
import Paper7.MainUniformWordFiles
import Paper7.NativeBinaryThresholdDigits

namespace Paper7.WilliamsTableau.Fields
open MainUniform MainUniform.Numbers NativeDfsControl NativeDfsControl.Files CircuitEncoding NativeBinary
open FiniteThreshold
abbrev B {α:Type} (s:α→Word) (w n:α→ℕ):=Computes s (fun x=>Code.field (w x) (n x))
theorem rev {α:Type} {s f:α→Word} (u:Computes s f):Computes s (fun x=>(f x).reverse):=
  u.then_ (CircuitBlocks.Boundary.Deployment.reverse_file.computes.reindex f)
theorem big (w n:ℕ) (fit:n<2^w):(Code.field w n).reverse=encode w (n:FinitePrecision.Word w):=by
  rw [Code.field,NativePublicBinary.reverse_ofFn,encode_cast,←number_digits w n fit,number_low,number_digits w n fit]
theorem plain {α:Type} {s:α→Word} {w n:α→ℕ} (fit:∀x,n x<2^w x) (u:B s w n):
    Words.Out s w (fun x=>(n x:ℤ)):=by
  apply (rev u).congr;intro x;simp only [Int.cast_natCast];exact big _ _ (fit x)
theorem fields {α:Type} {s:α→Word} {w n:α→ℕ} (fit:∀x,n x<2^w x) (u:Words.Out s w (fun x=>(n x:ℤ))):
    B s w n:=by
  apply (rev u).congr;intro x;simp only [Int.cast_natCast,←big _ _ (fit x),List.reverse_reverse]
theorem plusMod {α:Type} {s:α→Word} {w a b:α→ℕ} (aa:∀x,a x<2^w x) (bb:∀x,b x<2^w x)
    (u:B s w a) (v:B s w b):B s w (fun x=>(a x+b x)%2^(w x)):=by
  apply fields (fun x=>Nat.mod_lt _ (Nat.two_pow_pos _))
  apply (Words.arithmetic s w _ _ .add (plain aa u) (plain bb v)).congr;intro x
  simp only [Words.operation,Int.cast_natCast,←Nat.cast_add,encode_cast,low_mod]
theorem add {α:Type} {s:α→Word} {w a b:α→ℕ} (fit:∀x,a x+b x<2^w x) (u:B s w a) (v:B s w b):B s w (fun x=>a x+b x):=by
  apply (plusMod (fun x=>(Nat.le_add_right ..).trans_lt (fit x)) (fun x=>(Nat.le_add_left ..).trans_lt (fit x)) u v).congr
  intro x;exact congrArg (Code.field _) (Nat.mod_eq_of_lt (fit x))
theorem unary {α:Type} {s:α→Word} {w n:α→ℕ} (fit:∀x,n x<2^w x) (width:N s w) (val:N s n):B s w n:=
  RowArgument.Query.field_bits s w n fit width val
theorem field_inj (w:ℕ) {a b:ℕ} (aa:a<2^w) (bb:b<2^w):(Code.field w a=Code.field w b)↔a=b:=by
  constructor
  · intro h;exact (number_digits w a aa).symm.trans ((congrArg number (List.ofFn_injective h)).trans (number_digits w b bb))
  · rintro rfl;rfl
theorem equal {α:Type} {s:α→Word} {w a b:α→ℕ} (aa:∀x,a x<2^w x) (bb:∀x,b x<2^w x)
    (u:B s w a) (v:B s w b):SparseLogic.Test s (fun x=>a x=b x):=by
  apply (MeasurementVector.equal_ u v).congr;intro x;apply congrArg (fun b:Bool=>[b]);apply Bool.eq_iff_iff.mpr;simp only [decide_eq_true_eq,SparseLogic.yes];exact field_inj _ (aa x) (bb x)
theorem widen (w n:ℕ) (fit:n<2^w):Code.field (w+1) n=false::Code.field w n:=by
  simp only [Code.field,List.ofFn_succ,digits,Fin.cases_zero,Fin.cases_succ,Nat.mod_eq_of_lt fit,
    decide_eq_false (Nat.not_le.mpr fit)]
theorem wider {α:Type} {s:α→Word} {w n:α→ℕ} (fit:∀x,n x<2^w x) (u:B s w n):B s (fun x=>w x+1) n:=by
  apply ((constant s [false]).computes.append u).congr;intro x;exact (widen _ _ (fit x)).symm
theorem top (w:ℕ):Code.field (w+1) (2^w)=true::Code.field w 0:=by
  simp only [Code.field,List.ofFn_succ,digits,Fin.cases_zero,Fin.cases_succ,Nat.mod_self,le_refl,decide_true]
theorem high {α:Type} {s:α→Word} {w:α→ℕ} (width:N s w):B s (fun x=>w x+1) (fun x=>2^(w x)):=by
  have z:=unary (fun x=>Nat.two_pow_pos (w x)) width (const s 0)
  apply ((constant s [true]).computes.append z).congr;intro x;exact (top _).symm
end Paper7.WilliamsTableau.Fields
#print axioms Paper7.WilliamsTableau.Fields.plusMod
#print axioms Paper7.WilliamsTableau.Fields.high
