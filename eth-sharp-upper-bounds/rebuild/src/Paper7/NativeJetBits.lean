import Paper7.NativeJetMask

namespace Paper7.NativeJetBits
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
open FinitePrecision PermissionJetRingRegisters PermissionJetProductCell Polynomial
open scoped Polynomial

def file (w ell e flags unit base count:ℕ):List Row:=
  (List.range count).flatMap (fun i=>maskRows (NativeJetStore.size w ell e) unit (flags+i)
    (base+i*NativeJetStore.size w ell e))
def family (w ell e flags unit base count:Term k):Family k:=
  let i:Term (k+1):=.var (Fin.last k)
  .each count (maskTemplate (NativeJetStore.sizeT w.up ell.up e.up) unit.up (flags.up.plus i)
    (base.up.plus (i.times (NativeJetStore.sizeT w.up ell.up e.up))))
theorem printed (w ell e flags unit base count:Term k) (v:Fin k→ℕ):
    (family w ell e flags unit base count).rows v=
      file (w.eval v) (ell.eval v) (e.eval v) (flags.eval v) (unit.eval v) (base.eval v) (count.eval v):=by
  simp only [family,Family.rows,mask_template,NativeJetStore.sizeT,NativeJetStore.size,Term.times_value,
    Term.lifted,Term.plus,Term.eval,Bin.eval,extend,Fin.lastCases_last,file]

theorem produced (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    (w ell flags unit base cap:ℕ) (m:ℤ→Bool)
    (unitfit:unit+NativeJetStore.size w ell (n+1)≤base) (flagsfit:flags+cap≤base)
    (one:rep f hm degree m unit (1:AlgebraWord f w ell)) (N:ℕ) (within:N≤cap):
    let out:=rows 0 m (file w ell (n+1) flags unit base N)
    (∀j:ℕ,j < base → out j=m j) ∧
      ∀i < N,rep f hm degree out (base+i*NativeJetStore.size w ell (n+1))
        (if m (flags+i:ℕ) then (1:AlgebraWord f w ell) else 0):=by
  let S:=NativeJetStore.size w ell (n+1)
  induction N with
  | zero=>exact ⟨fun _ _=>rfl,fun _ h=>False.elim (by omega)⟩
  | succ N ih=>
    have prior:=ih (by omega)
    let mid:=rows 0 m (file w ell (n+1) flags unit base N)
    have live:rep f hm degree mid unit (1:AlgebraWord f w ell):=
      unchanged f hm degree 1 prior.1 unitfit one
    have step:=NativeJetMask.masked f hm degree mid unit (flags+N) (base+N*S) 1
      (unitfit.trans (Nat.le_add_right _ _)) (by omega) live
    have bit:mid (flags+N:ℕ)=m (flags+N:ℕ):=prior.1 _ (by omega)
    rw [bit] at step
    have more:file w ell (n+1) flags unit base (N+1)=file w ell (n+1) flags unit base N++
        maskRows S unit (flags+N) (base+N*S):=by
      simp only [file,List.range_succ,List.flatMap_append,List.flatMap_singleton,S]
    dsimp only
    rw [more,rows_append]
    refine ⟨fun j hj=>(step.1 j (by omega)).trans (prior.1 j hj),?_⟩
    intro i hi
    by_cases eq:i=N
    · subst i;exact step.2
    · have lt:i < N:=by omega
      exact unchanged f hm degree _ step.1
        (by change base+i*S+S≤base+N*S;nlinarith) (prior.2 i lt)

end Paper7.NativeJetBits
#print axioms Paper7.NativeJetBits.produced
