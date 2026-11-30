import Paper7.NativeDfsProbeWord
import Paper7.NativePublicWord
import Paper7.NativeJetArrayFile

/-! Decode the numerical probe index by a fixed finite program. All
U,V coordinates are written into one reusable destination register. -/
namespace Paper7.NativeDfsProbe
open NativeBinary FinitePrecision WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
open PermissionJetRingRegisters PermissionJetProductCell PermissionModulusUnitDifference CircuitLanguages.Preparation
open scoped Polynomial

def slots (w ell e src d:Term k):Family k:=.each (ell.times e) (block w.up e.up src.up (ResidueSlices.index k)
  (d.up.plus (w.up.times (ResidueSlices.index k))))

theorem complete (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (deg:f.natDegree=n+1)
    (w ell e src d:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (a:Fin (2^(n+1))) (size_:e.eval v=n+1)
    (fit:src.eval v+e.eval v≤d.eval v) (raw:view m (src.eval v) (e.eval v)=BitStream.low (e.eval v) a.val []):
    let out:=rows 0 m ((slots w ell e src d).rows v)
    (∀j:ℕ,j<d.eval v → out j=m j) ∧ rep f hm deg out (d.eval v) (sample f (n+1) (w.eval v) (ell.eval v) a):=by
  let W:=w.eval v;let E:=e.eval v;let L:=ell.eval v;let D:=d.eval v;let A:=src.eval v
  have es:E=n+1:=size_
  let dst:=d.up.plus (w.up.times (ResidueSlices.index k))
  let body:=block w.up e.up src.up (ResidueSlices.index k) dst
  let each_:=fun i=>(body.rows (extend v i))
  have at_ (i:ℕ):dst.eval (extend v i)=D+W*i:=by
    change d.up.eval (extend v i)+(w.up.times (ResidueSlices.index k)).eval (extend v i)=_
    rw [Term.lifted,Term.times_value,Term.lifted];simp only [ResidueSlices.index,Term.eval,extend,Fin.lastCases_last];rfl
  have eq:(slots w ell e src d).rows v=(List.range (L*E)).flatMap each_:=by rw [slots,Family.rows,Term.times_value]
  have steps (i:ℕ) (_:i<L*E) (b:ℤ→Bool) (pre:∀j:ℕ,j<D → b j=m j):
      (∀j:ℕ,j<D+W*i → rows 0 b (each_ i) j=b j) ∧ view (rows 0 b (each_ i)) (D+W*i) W=encode W (flat W E a.val i):=by
    have prior:view b A E=BitStream.low E a.val []:=(below_view m b D A E pre fit).trans raw
    have field:=word_value w.up e.up src.up (ResidueSlices.index k) dst (extend v i) b a.val
    simp only [Term.lifted,at_,ResidueSlices.index,Term.eval,extend,Fin.lastCases_last] at field
    have out:=field (fit.trans (Nat.le_add_right ..)) prior
    exact ⟨out.1,out.2.trans (congrArg (fun z:ℕ=>encode z (flat z E a.val i)) (Term.lifted w v i))⟩
  obtain ⟨before,words⟩:=PermissionWordOutputs.scan W D (L*E) m each_ (flat W E a.val) steps
  rw [eq];refine ⟨before,?_⟩;intro r i hr hi
  have ik:i<E:=by rw [es];exact hi
  have loc:r*E+i<L*E:=PermissionCoordinateGrid.address_lt _ _ _ _ hr ik
  have val_:flat W E a.val (r*E+i)=coordinate W a.val r i:=by
    by_cases z:r=0
    · rw [z,Nat.zero_mul,Nat.zero_add];simp only [flat,coordinate,ik,true_and]
    · have not_:¬r*E+i<E:=by have h0:E≤r*E:=Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero z);omega
      simp [flat,coordinate,z,not_]
  have co:=components f hm deg a (⟨r,hr⟩:Fin L) (⟨i,hi⟩:Fin (n+1)) (w:=W)
  have addr:slot W D (n+1) r i=D+W*(r*E+i):=by rw [slot,es]
  exact addr ▸ (words _ loc).trans (congrArg (encode W) (val_.trans co.symm))

def stage (w ell e number dest cap:Term k):Family k:=
  let src:=cap.plus (.constant 1);let tmp:=src.plus e
  .seq (NativePublicWord.fill e number src tmp) (.seq (slots w ell e src tmp)
    (copyTemplate (NativeJetStore.sizeT w ell e) tmp dest))

theorem filled (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (deg:f.natDegree=n+1)
    (w ell e number dest cap:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (a:Fin (2^(n+1))) (size_:e.eval v=n+1) (num:number.eval v=a.val)
    (fit:dest.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (n+1)≤cap.eval v+1):
    let out:=rows 0 m ((stage w ell e number dest cap).rows v)
    (∀j:ℕ,j≤cap.eval v → (j<dest.eval v ∨ dest.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (n+1)≤j) → out j=m j) ∧
      rep f hm deg out (dest.eval v) (sample f (n+1) (w.eval v) (ell.eval v) a):=by
  let src:=cap.plus (.constant 1);let tmp:=src.plus e
  let m1:=rows 0 m ((NativePublicWord.fill e number src tmp).rows v)
  let m2:=rows 0 m1 ((slots w ell e src tmp).rows v)
  have p:0<e.eval v:=by rw [size_];omega
  have a0:=NativePublicWord.filled e number src tmp v m p le_rfl
  rw [num] at a0
  have a1:=complete f hm deg w ell e src tmp v m1 a size_ le_rfl a0.2
  let S:=NativeJetStore.size (w.eval v) (ell.eval v) (n+1)
  have tmp_:tmp.eval v=cap.eval v+1+e.eval v:=rfl
  have sizeT:(NativeJetStore.sizeT w ell e).eval v=S:=by rw [NativeJetStore.sizeT,Term.times_value,Term.times_value,size_];rfl
  have out:=NativeJetStore.copied f hm deg m2 (tmp.eval v) (dest.eval v) _ (Or.inr (fit.trans (Nat.le_add_right ..))) a1.2
  dsimp only;rw [stage,Family.rows,Family.rows,rows_append,rows_append,copy_template,sizeT]
  refine ⟨?_,out⟩;intro j hj away
  exact (copy_other S _ _ j m2 away).trans ((a1.1 j (by omega)).trans (a0.1 j (by omega) (Or.inl (Nat.lt_succ.mpr hj))))
end Paper7.NativeDfsProbe
#print axioms Paper7.NativeDfsProbe.filled
