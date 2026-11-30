import Paper7.NativeExactQuotient
import Paper7.NativeCauchyMode

/-! The original tile stride is divided by the actual dyadic content
inside the program. No normalized quotient is present in its input. -/
namespace Paper7.NativeCauchyMachine
open NativeBinary NativeCauchy NativeDyadic WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
  FinitePrecision PermissionJetRingRegisters PermissionJetProductCell Polynomial
open scoped Polynomial

def normalizedBody (w ell e L center t excluded count a table cap:Term k):Family (k+4):=
  modeCode w.up.up.up.up ell.up.up.up.up e.up.up.up.up L.up.up.up.up
    center.up.up.up.up t.up.up.up.up excluded.up.up.up.up (.var (Fin.last (k+3)))
    count.up.up.up.up a.up.up.up.up table.up.up.up.up cap.up.up.up.up

def normalizedMode (w ell e L center t excluded period count a table cap:Term k):Family k:=
  scan L (distanceT t excluded)
    (NativeBoundedSelection.quotient period.up.up.up (gTerm k)
      (normalizedBody w ell e L center t excluded count a table cap))

theorem normalized_rows (w ell e L center t excluded period count a table cap:Term k) (v:Fin k→ℕ)
    {p:ℕ} (T O:Word p) (different:T≠O) (power:L.eval v=2^p)
    (tv:t.eval v=T.val) (ov:excluded.eval v=O.val) (divides:content T O∣period.eval v):
    (normalizedMode w ell e L center t excluded period count a table cap).rows v=
      (normalizedBody w ell e L center t excluded count a table cap).rows
        (extend (extend (extend (extend v (content T O)) (halfOdd T O)) (slope T O))
          (period.eval v/content T O)):=by
  obtain ⟨hg,hu,hs,gap_,period_,_⟩:=original_certificate T O different
  have dist:(distanceT t excluded).eval v=distance T.val O.val:=by
    simp only [distanceT,Term.plus,Term.minus,Term.eval,Bin.eval,tv,ov,distance]
  rw [normalizedMode,selected L (distanceT t excluded) _ v power
    (by simpa only [power] using hg) (by simpa only [power] using hu)
    (by simpa only [power] using hs) (gap_.trans dist.symm) (period_.trans power.symm)]
  have gval:(gTerm k).eval (extend (extend (extend v (content T O)) (halfOdd T O)) (slope T O))=
      content T O:=by simp only [gTerm,Term.lifted,Term.eval,extend,Fin.lastCases_last]
  rw [NativeBoundedSelection.quotient_selected _ _ _ _
    (by rw [gval];exact content_pos T O)
    (by simpa only [Term.lifted,gval] using divides)]
  simp only [Term.lifted,gval]

theorem normalized_value (w ell e L center t excluded period count a table_ cap:Term k) (v:Fin k→ℕ)
    (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {r:ℕ}
    (degree:f.natDegree=r+1) (ed:e.eval v=r+1)
    {p:ℕ} (C T O:Word p) (different:T≠O) (power:L.eval v=2^p)
    (cv:center.eval v=C.val) (tv:t.eval v=T.val) (ov:excluded.eval v=O.val)
    (divides:content T O∣period.eval v)
    (mem:ℤ→Bool) (z:AlgebraWord f (w.eval v) (ell.eval v))
    (ha:a.eval v+NativeJetStore.size (w.eval v) (ell.eval v) (r+1)≤cap.eval v+1)
    (ht:table_.eval v+w.eval v*((r+1)*(r+1)*(r+1))≤cap.eval v+1)
    (az:rep f hm degree mem (a.eval v) z)
    (tc:tableHolds mem (r+1) (table_.eval v) (PermissionJetRingRegisters.table (n:=r) f (w.eval v))):
    let S:=NativeJetStore.size (w.eval v) (ell.eval v) (r+1)
    let out:=rows 0 mem ((normalizedMode w ell e L center t excluded period count a table_ cap).rows v)
    (∀j:ℕ,j≤cap.eval v → out j=mem j) ∧
    rep f hm degree out (cap.eval v+2*S+1)
      (mode C T O (period.eval v/content T O) (count.eval v) z):=by
  let V:=extend (extend (extend (extend v (content T O)) (halfOdd T O)) (slope T O))
    (period.eval v/content T O)
  have wV:w.up.up.up.up.eval V=w.eval v:=by simp only [V,Term.lifted]
  have ellV:ell.up.up.up.up.eval V=ell.eval v:=by simp only [V,Term.lifted]
  have result_:=mode_value w.up.up.up.up ell.up.up.up.up e.up.up.up.up L.up.up.up.up
    center.up.up.up.up t.up.up.up.up excluded.up.up.up.up (.var (Fin.last (k+3))) count.up.up.up.up
    a.up.up.up.up table_.up.up.up.up cap.up.up.up.up V f hm degree
    (by simpa only [V,Term.lifted] using ed) C T O different
    (by simpa only [V,Term.lifted] using power) (by simpa only [V,Term.lifted] using cv)
    (by simpa only [V,Term.lifted] using tv) (by simpa only [V,Term.lifted] using ov)
  rw [wV,ellV] at result_
  have ready:=result_ mem z (by simpa only [V,Term.lifted] using ha)
    (by simpa only [V,Term.lifted] using ht) (by simpa only [V,Term.lifted] using az)
    (by simpa only [V,Term.lifted] using tc)
  dsimp only
  rw [normalized_rows _ _ _ _ _ _ _ _ _ _ _ _ _ T O different power tv ov divides]
  simpa only [normalizedBody,V,Term.lifted,Term.eval,extend,Fin.lastCases_last] using ready

#print axioms normalized_rows
#print axioms normalized_value
end Paper7.NativeCauchyMachine
