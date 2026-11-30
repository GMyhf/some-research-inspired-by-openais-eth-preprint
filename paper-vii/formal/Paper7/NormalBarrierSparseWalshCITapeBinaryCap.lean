import Paper7.NormalBarrierSparseWalshCITapeSignedMagnitude
import Paper7.MainUniformHermiteParameters

/-! The cap stays binary even if its value exceeds the cube size.
The machine reads the original cap field, compares it to the actual
power of two, and prints either k or 2k in a word that also fits all
bin ordinals. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.BinaryCap
open NativeDfsControl NativeDfsControl.Files NativeBinary CircuitLanguages CircuitLanguages.Preparation
open MainUniform MainUniform.Numbers TapeSeed

theorem extend {α:Type} {s:α→Word} {w v n:α→ℕ} (old:N s w) (width:N s v)
    (raw:Words.Out s w (fun x=>(n x:ℤ))) (fit:∀x,n x<2^w x):Words.Out s v (fun x=>(n x:ℤ)) := by
  have plus_:Words.Out s (fun x=>w x+1) (fun x=>(n x:ℤ)):=by
    apply (raw.append (constant s [false]).computes).congr;intro x
    simp only [Int.cast_natCast,encode_cast,NativeBinaryGeometrySplit.low_split,Nat.div_eq_of_lt (fit x)]
    rfl
  apply SignedLiteral.resize _ _ _ (fun _=>Nat.succ_pos _) _ (plus old (const s 1)) width plus_
  intro x;simp only [Int.natAbs_natCast,pow_succ];have h:=fit x;omega

def W (p:Origin) (t:ℕ):=p.B t+p.v+Fields.width p.s+4
theorem sourceWidth:N Origin.source (fun p=>Fields.width p.s) := by
  apply (ShortFiles.length_ (show Computes Origin.source (fun p=>CircuitEncoding.Code.field (Fields.width p.s) p.s) from (copy _).computes.second)).congr
  intro p;exact congrArg tally (CircuitEncoding.Code.field_length ..)
theorem raw:Words.Out Origin.source (fun p=>Fields.width p.s) (fun p=>(p.s:ℤ)) := by
  let field:=fun p:Origin=>CircuitEncoding.Code.field (Fields.width p.s) p.s
  have r:Computes Origin.source field:=(copy _).computes.second
  apply (r.then_ (CircuitBlocks.Boundary.Deployment.reverse_file.reindex field).computes).congr
  intro p;simp only [Function.comp_apply,field,PermissionExposedParameterField.field_reverse _ _ (Fields.width_pos p.s),
    List.reverse_reverse,Int.cast_natCast,encode_cast]

theorem capacity (t:ℕ) (tp:0<t):N Origin.source (fun p=>W p t):=
  plus (plus (plus (B_ t tp) padded_) sourceWidth) (const _ 4)
theorem power_fits (p:Origin) (t:ℕ):2^p.v<2^(W p t):=Nat.pow_lt_pow_right (by decide) (by dsimp [W];omega)
theorem small (p:Origin) (t:ℕ):2*p.k<2^(W p t) := by
  have x:p.k≤2^p.v:=min_le_right ..
  have y:2^(p.v+1)<2^(W p t):=Nat.pow_lt_pow_right (by decide) (by dsimp [W];omega)
  rw [pow_succ] at y;omega
theorem clipped (t:ℕ) (tp:0<t):Words.Out Origin.source (fun p=>W p t) (fun p=>(p.k:ℤ)) := by
  let s:=Origin.source;let w:=fun p=>W p t
  have width:=capacity t tp
  have n:=extend sourceWidth width raw (fun p=>Fields.width_pos p.s)
  have cap:Words.Out s w (fun p=>((2^p.v:ℕ):ℤ)):=by
    apply (SignedTape.power width padded_).congr;intro p;push_cast;rfl
  have a (p:Origin):p.s<2^(w p):=(Fields.width_pos _).trans_le (Nat.pow_le_pow_right (by decide) (by change Fields.width p.s≤W p t;dsimp [W];omega))
  have less:=BinaryOrder.less_ s w _ _ a (fun p=>power_fits p t) n cap
  apply (Loops.choose less n cap).congr;intro p
  by_cases h:p.s<2^p.v
  · simp [Origin.k,h,min_eq_left h.le]
  · simp [Origin.k,h,min_eq_right (Nat.le_of_not_lt h),w]
theorem twice (t:ℕ) (tp:0<t):Words.Out Origin.source (fun p=>W p t) (fun p=>((2*p.k:ℕ):ℤ)):=by
  have r:=clipped t tp;apply (Words.arithmetic _ _ _ _ .add r r).congr;intro p;simp [Words.operation,two_mul]

end Paper7.NormalBarrier.SparseWalshCI.BinaryCap
#print axioms Paper7.NormalBarrier.SparseWalshCI.BinaryCap.twice

