import Paper7.NativeMersenneGeometryChoice
import Paper7.NativeMersenneScalarOutput
import Paper7.AlgebraPermissionExposedSliceFile

/-! One standard binary transducer reads public full-sheet dimensions,
derives the hidden support sizes by bounded scans and writes the entire
ordinary word equal to the selected sum. -/
noncomputable section
namespace Paper7.NativeMersenne.Machine
open FinitePrecision NativeBinary NativeCauchy NativePackets PermissionJetRingRegisters
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat ReductionLanguages CircuitLanguages Polynomial
open scoped Polynomial BigOperators
attribute [local instance] Scale.tableType

def params (w ell n a H B:ℕ):Fin 6→ℕ:=![w,ell,n,a,H,B]
def dims (s p ell n:ℕ):Fin 6→ℕ:=params (Scale.width s p) ell n (Scale.a s) (Scale.side s/2) (Scale.allPackets s)
theorem fields (w ell n a H B:ℕ):
    let v:=params w ell n a H B
    v 0=w ∧ v 1=ell ∧ v 2=n ∧ v 3=a ∧ v 4=H ∧ v 5=B:=⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
@[irreducible] def fixed:Family 6:=discover (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)
def headCell:Term 6:=(start (.var 0) (.var 1) (.var 2) (twice (.var 4))).base

theorem at_params (wt et nt K chosen H P:Term k) (v:Fin k→ℕ) (w ell n count:ℕ)
    (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) (degree:f.natDegree=n+1)
    (wv:wt.eval v=w) (ev:et.eval v=ell) (nv:nt.eval v=n) (pv:P.eval v=count)
    (a j:ℕ) (pos:0<a) (Kv:K.eval v=2^a) (Hv:H.eval v=2^a/2) (pick:chosen.eval v=2^j-1):
    rep f hm degree (rows 0 (memory (payload f hm degree w ell)) ((code wt et nt K chosen H P).rows v))
      ((start wt et nt K).base.eval v)
      (total (AlgebraWord f w ell) j (origin a) (rootPoint a) (evenBank count j a) (oddBank count a)):=by
  subst w ell n count;exact represented wt et nt K chosen H P v f hm degree a j pos Kv Hv pick

theorem first_word (s p:ℕ) (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (deg:f.natDegree=n+1) (ell:ℕ) (positive:0<ell):
    let v:=dims s p ell n;let xs:=payload f hm deg (Scale.width s p) ell
    view (rows 0 (memory xs) (fixed.rows v)) (headCell.eval v) (Scale.width s p)=
      encode (Scale.width s p) (∑β:Scale.typedTable s,Scale.sourceValue s p β):=by
  let v:=dims s p ell n
  let e1:=extend v (Scale.sq s);let e2:=extend e1 (Scale.k s);let e3:=extend e2 (Scale.chosen s)
  let w:Term 6:=.var 0;let t:Term 6:=.var 1;let n_:Term 6:=.var 2;let a:Term 6:=.var 3;let H:Term 6:=.var 4;let B:Term 6:=.var 5
  let K:=twice H.up.up.up;let ch:Term 9:=(last 7).up;let P:Term 9:=last 8
  have fs:=fields (Scale.width s p) ell n (Scale.a s) (Scale.side s/2) (Scale.allPackets s)
  have after:=discovered w t n_ a H B v s fs.2.2.2.1 fs.2.2.2.2.1 fs.2.2.2.2.2
  have half:2*(Scale.side s/2)=Scale.side s:=by
    have eq_:Scale.side s=2*(32*Scale.sq s*(Scale.k s+1)):=by rw [(Scale.scaled s).2.2.1];ring
    rw [eq_,Nat.mul_div_cancel_left _ (by decide:0<2)]
  have kv:K.eval e3=2^Scale.a s:=by
    simp only [K,twice,Term.times_value,Term.eval,e3,e2,e1,Term.lifted];exact half
  have ev (x:Term 6):x.up.up.up.eval e3=x.eval v:=by simp only [e3,e2,e1,Term.lifted]
  have hv:H.up.up.up.eval e3=Scale.side s/2:=(ev H).trans fs.2.2.2.2.1
  have wv:w.up.up.up.eval e3=Scale.width s p:=(ev w).trans fs.1
  have tv:t.up.up.up.eval e3=ell:=(ev t).trans fs.2.1
  have nv:n_.up.up.up.eval e3=n:=(ev n_).trans fs.2.2.1
  have cv:ch.eval e3=Scale.k s:=by simp only [ch,e3,Term.lifted,e2,last_value]
  have pv:P.eval e3=Scale.chosen s:=last_value e2 _
  have real_:=at_params w.up.up.up t.up.up.up n_.up.up.up K ch H.up.up.up P e3 (Scale.width s p) ell n (Scale.chosen s)
    f hm deg wv tv nv pv (Scale.a s) (Scale.j s) (Scale.pos_a s) kv hv cv
  have base:(start w.up.up.up t.up.up.up n_.up.up.up K).base.eval e3=headCell.eval v:=by
    simp only [start,headCell,NativeJetBinaryPower.zeroT,NativeJetBinaryPower.tableT,NativeJetBinaryPower.sizeT,
      Term.plus,Term.times_value,Term.eval,Bin.eval,ev];rfl
  rw [base] at real_
  have code_:fixed.rows v=(code w.up.up.up t.up.up.up n_.up.up.up K ch H.up.up.up P).rows e3:=by
    rw [fixed];exact after
  dsimp only;rw [code_]
  have at_:=real_ 0 0 positive (by omega)
  simpa only [PermissionJetProductCell.slot,Nat.zero_mul,Nat.add_zero,Nat.mul_zero,source_scalar s p f hm deg ell positive] using at_

theorem ordinary:
    ∃D:Decider,∃o:Fin D.k,∃compute:Input→Input,∃A d:ℕ,Preparation.PrintsWithin D o compute (fun N=>A*(N+1)^d) ∧
      ∀(s p:ℕ) (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (deg:f.natDegree=n+1) (ell:ℕ),0<ell →
        let w:=Scale.width s p;let xs:=payload f hm deg w ell
        Fields.bits (compute (RawFamily.binarySource (by decide:6≤252) (dims s p ell n) xs))=
          encode w (∑β:Scale.typedTable s,Scale.sourceValue s p β):=by
  obtain ⟨D,o,F,A,d,printer,yes⟩:=PermissionExposedSliceFile.ordinary fixed (by decide) headCell (.var 0)
  refine ⟨D,o,F,A,d,printer,?_⟩
  intro s p f hm n deg ell positive
  exact (yes (dims s p ell n) _).trans (first_word s p f hm deg ell positive)

end Paper7.NativeMersenne.Machine
#print axioms Paper7.NativeMersenne.Machine.ordinary
