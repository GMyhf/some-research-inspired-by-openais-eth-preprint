import Paper7.WordMemoryPublicPackingFields

/-! A physically generated packed clock row writes all low fields,
the complete little-endian timestamp and the original high address with its
sentinel. All cells outside the selected word remain intact. -/
namespace Paper7.WordSimulation.PackedLog.Reply.PublicFile.Packing
open Arithmetic MultiTape MultiTape.Flat MultiTape.Interpreter MultiTape.CounterCode.Stmt.Emitter
open Bitonic Bitonic.PublicAIG.Render
open ProcessorTrace (pinNo pinWidth requestAt)

theorem timed (K x d : ℕ) (m : ℤ → Bool):
    let M:=rows 0 m (stampRows (slots K) x d)
    (∀j:Fin K,M (d+j.val:ℕ)=x.testBit j.val) ∧ ∀a:ℕ,(a<d ∨ d+K ≤ a) → M a=m a:=by
  have vector_:stampRows (slots K) x d=List.ofFn (fun j:Fin K=>stampRow d x j.val):=by
    rw [stamp_slots];apply List.ext_getElem
    · simp
    · intro i hi hj;simp
  rw [vector_];apply columns _ _ _ _ (fun _=>rfl)
  intro j w _;exact read_constant ..

def rowPlan (b B : ℕ) (S k x q d : Term p):Source p:=
  let time:=offset d (B+1)
  combine (only (lowTemplate b B q d)) (combine (stamp S x time) (only (highTemplate b B q (time.plus k))))

theorem one_row (b B : ℕ) (S k x q d : Term p) (v : Fin p → ℕ) (m : ℤ → Bool)
    (bound:S.eval v=slots (k.eval v)) (src:q.eval v+pinWidth b B ≤ d.eval v):
    let M:=result ((rowPlan b B S k x q d).chunks v) m
    M.2=[] ∧
    (∀j:Fin (PackedLog.width b B (k.eval v)),M.1 (d.eval v+j.val:ℕ)=lane (k.eval v) (x.eval v) (requestAt (b:=b) (B:=B) m (q.eval v)) j.val) ∧
    ∀a:ℕ,(a<d.eval v ∨ d.eval v+PackedLog.width b B (k.eval v) ≤ a) → M.1 a=m a:=by
  let D:=d.eval v;let Q:=q.eval v;let K:=k.eval v;let X:=x.eval v
  let L:=D+(B+1);let H:=L+K
  let A:=rows 0 m (List.ofFn (lowRow b B Q D))
  let E:=rows 0 A (stampRows (slots K) X L)
  let F:=rows 0 E (List.ofFn (highRow b B Q H))
  have same:result ((rowPlan b B S k x q d).chunks v) m=(F,[]):=by
    simp only [rowPlan,combine,only,make,stamp,low_rows,high_rows,bound,List.cons_append,List.nil_append]
    rfl
  rw [same]
  obtain ⟨low,oldA⟩:=low_value b B Q D m src
  obtain ⟨time,oldE⟩:=timed K X L A
  obtain ⟨high,oldF⟩:=high_value b B Q H E (src.trans (by dsimp [H,L];omega))
  have srcE:requestAt (b:=b) (B:=B) E Q=requestAt m Q:=by
    funext i
    have h:Q+(pinNo i).val<D:=by have:=(pinNo i).isLt;change Q+pinWidth b B ≤ D at src;omega
    exact (oldE _ (Or.inl (by dsimp [L];omega))).trans (oldA _ (Or.inl h))
  change ∀i:Fin (b+1),F (H+i.val:ℕ)=hiValue (requestAt E Q) i at high
  rw [srcE] at high
  refine ⟨rfl,?_,?_⟩
  · intro j
    change F (D+j.val:ℕ)=lane K X (requestAt (b:=b) (B:=B) m Q) j.val
    by_cases small:j.val<B+1
    · let u:Fin (B+1):=⟨j.val,small⟩
      have keep:(F (D+j.val:ℕ))=A (D+j.val:ℕ):=
        (oldF _ (Or.inl (by dsimp [H,L];omega))).trans (oldE _ (Or.inl (by dsimp [L];omega)))
      rw [keep,show A (D+j.val:ℕ)=_ from low u]
      by_cases low_:j.val<B
      · simp [u,lowPin,lane,low_]
      · have flag:j.val=B:=by omega
        simp [u,lowPin,lane,flag]
    · by_cases timed_:j.val<B+1+K
      · let u:Fin K:=⟨j.val-(B+1),by omega⟩
        have addr:D+j.val=L+u.val:=by dsimp [L,u];omega
        have val:E (L+u.val:ℕ)=X.testBit u.val:=time u
        rw [show F (D+j.val:ℕ)=E (D+j.val:ℕ) from oldF _ (Or.inl (by dsimp [H,L];omega)),addr,val]
        simp [lane,u,show ¬j.val<B by omega,show j.val≠B by omega,timed_]
      · let u:Fin (b+1):=⟨j.val-(B+1+K),by have h:=j.isLt;change j.val<B+1+K+(b+1) at h;omega⟩
        have addr:D+j.val=H+u.val:=by dsimp [H,L,u];omega
        rw [addr,high]
        simp only [hiValue,lane,u,dif_neg (show ¬j.val<B by omega),if_neg (show j.val≠B by omega),if_neg timed_]
  · intro a outside
    change a<D ∨ D+(B+1+K+(b+1)) ≤ a at outside
    exact (oldF a (by dsimp [H,L];omega)).trans ((oldE a (by dsimp [L];omega)).trans (oldA a (by omega)))

end Paper7.WordSimulation.PackedLog.Reply.PublicFile.Packing
#print axioms Paper7.WordSimulation.PackedLog.Reply.PublicFile.Packing.one_row
