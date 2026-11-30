import Paper7.AlgebraPermissionCompanionCanonical
import Paper7.AlgebraPermissionJetRingRegisters
import Paper7.AlgebraPermissionJetProductPrint

/-! Compute all coefficients of the same two arbitrary original jets
in one execution, from their arrays and the defining polynomial.
The output bank can be reused without rerunning the child computation. -/
namespace Paper7.PermissionJetProductOriginal
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter FinitePrecision NativeFinite
  PermissionCompanionSource PermissionCompanionCombined PermissionCompanionPolynomial PermissionJetRingRegisters
  PermissionJetProductCell PermissionCoordinateGrid PermissionCoordinateJet MainReconstruction Polynomial
open scoped Polynomial
def code_ (w ell n:ℕ):List Row:=
  let e:=n+1;let t:=start w ell e;let d:=bank w ell e
  PermissionCompanionTable.tableRows w n t d++PermissionJetProductFile.full w ell e 0 (w*(ell*e)) t d

def allT (w ell n:Term h):Family h:=
  let e:=n.plus (.constant 1);let v:=w.times (ell.times e);let t:=tableStartT w ell e;let d:=PermissionCoordinatePrinter.bankT w ell e
  .seq (.seq (PermissionCompanionPrint.tableT w n t d ((Term.constant 2).times e)) (scatterT w e t d))
    (PermissionJetProductPrint.fullT w ell e (.constant 0) v t d)
theorem emitted (w ell n:Term h) (v:Fin h→ℕ):(allT w ell n).rows v=code_ (w.eval v) (ell.eval v) (n.eval v):=by
  dsimp only [allT,Family.rows]
  rw [PermissionCompanionPrint.printed_table,scatter,PermissionJetProductPrint.printed]
  simp only [tableStartT,PermissionCoordinatePrinter.bankT,Term.times_value,Term.plus,Term.eval,Bin.eval,code_,
    PermissionCompanionTable.tableRows,scatterCode,bank,start]
@[irreducible] def machineFamily:Family 3:=allT (.var 0) (.var 1) (.var 2)

variable (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
theorem output {w ell:ℕ} (x y:AlgebraWord f w ell):
    let e:=n+1;let xs:=file ell (array f hm degree x) (array f hm degree y) (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f)
    let out:=rows 0 (memory xs) (code_ w ell n)
    xs.length=w*(2*(ell*e)+e) ∧ rep f hm degree out (bank w ell e) (x*y):=by
  let e:=n+1;let c:=TruncatedProbeMenu.reduce w∘coeffs (n:=n) f
  let v:=w*(ell*e);let t:=start w ell e;let d:=bank w ell e
  let X:=array f hm degree x;let Y:=array f hm degree y
  let m:=memory (file ell X Y c);let p:=rows 0 m (PermissionCompanionTable.tableRows w n t d)
  obtain ⟨len,xs,ys,coeff⟩:=raw ell X Y c
  have h:=sizes w ell n
  obtain ⟨old,tableData⟩:=PermissionCompanionTable.produced t d c m h.1 h.2.le coeff
  have twice:v+v=t:=by dsimp only [v,t,start];ring
  have tv:0+v≤t ∧ v+v=t:=⟨by omega,twice⟩
  have ax:rep f hm degree m 0 x:=by intro r i hr hi;simpa only [slot,Nat.zero_add,xAddr] using xs r i hr hi
  have by_:rep f hm degree m v y:=by
    intro r i hr hi;convert ys r i hr hi using 2;unfold slot yAddr v;ring
  have ca:tableHolds p e t (PermissionJetRingRegisters.table (n:=n) f w):=by
    intro i j k hi hj hk;change k<n+1 at hk
    simpa only [PermissionJetRingRegisters.table,PermissionCompanionSource.matrix,dif_pos hk,coeffAt,c] using tableData ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩
  have td:t≤d:=(Nat.le_add_right t _).trans_eq h.2
  have computed:=multiply f hm degree p 0 v t d x y ⟨tv.1.trans td,tv.2 ▸ td,h.2.le⟩
    (unchanged f hm degree x old tv.1 ax) (unchanged f hm degree y old tv.2.le by_) ca
  dsimp only;simp only [code_,rows_append];exact ⟨len,computed.2⟩

theorem physical:
    ∃C h:ℕ,∀(w ell n:ℕ) (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) (degree:f.natDegree=n+1) (N:ℕ),
      w≤N → ell≤N → n+1≤N → ∀x y:AlgebraWord f w ell,∃t,t≤C*(N+1)^h ∧
        let F:=machineFamily;let v:Fin 3→ℕ:=![w,ell,n]
        let xs:=file ell (array f hm degree x) (array f hm degree y) (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f)
        let R:=run F.machine (F.boot v (memory xs)) t
        let out:=fun z=>R.tape ((RecordSource.Physical.Producer.rear (3+F.recordPrinter.scratch)).slot 3) z 0
        xs.length=w*(2*(ell*(n+1))+(n+1)) ∧
          (∀(q:Fin ell) (k:Fin (n+1)),view out (slot w (bank w ell (n+1)) (n+1) q k) w=
            encode w (coord (basis f hm degree) w (readJet ell q (x*y)) k)) ∧ F.machine.table[code (read R)]=none:=by
  let F:=machineFamily;obtain ⟨C,h,exec_⟩:=F.physical;refine ⟨C,h,?_⟩
  intro w ell n f hm degree N hw hl he x y;let v:Fin 3→ℕ:=![w,ell,n]
  let xs:=file ell (array f hm degree x) (array f hm degree y) (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f)
  obtain ⟨t,ht,done_,halt⟩:=exec_ v N (by intro i;fin_cases i <;> first | exact hw | exact hl | exact (Nat.le_succ n).trans he) (memory xs)
  have printed:F.rows v=code_ w ell n:=by unfold F machineFamily;exact emitted _ _ _ v
  obtain ⟨len,val⟩:=output f hm degree x y
  refine ⟨t,ht,len,?_,halt⟩;intro q k;rw [funext done_,printed]
  exact (val q k q.isLt k.isLt).trans (congrArg (encode w) (component f hm degree _ q k))
#print axioms physical
end Paper7.PermissionJetProductOriginal
