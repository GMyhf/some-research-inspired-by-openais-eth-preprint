import Paper7.NormalBarrierLocality

/-! Sum over every physical edge bit in the new binary host. The
equality taps eliminate precisely the original-wire stubs and copies.
The surviving state-bit sum is the field multiplication path. -/

noncomputable section
namespace Paper7.NormalBarrier.BitPath
open scoped BigOperators
open Fingerprint StatePath Module
attribute [local instance] Classical.decEq
variable {E S K:Type*} [Field K] [Algebra Bit K] {w b e:ℕ}

def pack (x:E→Bool) (d c:Fin w→Bool) (q:Fin (groups w b+1)→State b) : Assignment E w b
  | .inl a => x a
  | .inr (.inl i) => d i
  | .inr (.inr (.inl i)) => c i
  | .inr (.inr (.inr (j,h))) => q j h

def assignments (E:Type*) (w b:ℕ) : Assignment E w b≃(E→Bool)×(Fin w→Bool)×(Fin w→Bool)×(Fin (groups w b+1)→State b) where
  toFun y := (fun a => y (old a),fun i => y (stub i),fun i => y (copy i),fun j h => y (bundle j h))
  invFun pair := pack pair.1 pair.2.1 pair.2.2.1 pair.2.2.2
  left_inv y := by funext a; rcases a with a|i|i|⟨j,h⟩ <;> rfl
  right_inv pair := rfl

theorem pack_sum [Fintype E] (f:Assignment E w b→Bit) :
    ∑y,f y=∑x:E→Bool,∑d:Fin w→Bool,∑c:Fin w→Bool,∑q:Fin (groups w b+1)→State b,f (pack x d c q) := by
  let order := assignments E w b
  calc
    _ = ∑p:(E→Bool)×(Fin w→Bool)×(Fin w→Bool)×(Fin (groups w b+1)→State b),f (order.symm p) :=
      Fintype.sum_equiv order _ _ (fun y => congrArg f (order.symm_apply_apply y).symm)
    _ = _ := by simp only [Fintype.sum_prod_type]; rfl

def named (H:Host E S w) (x:E→Bool) := fun i => x (H.wire i)

theorem packed_old (H:Host E S w) (x:E→Bool) (c:Fin w→Bool) (q:Fin (groups w b+1)→State b) (s:S) :
    oldPorts H (pack x (named H x) c q) s=localBit H.endpt x s := by
  funext a side _
  cases side with
  | false => rfl
  | true =>
    cases eq:wireAt H a with
    | none => simp [oldPorts,inputBit,localBit,pack,eq]
    | some i => simp [oldPorts,inputBit,localBit,pack,eq,named,wireAt_sound H eq]

theorem tap_check (v d c:Fin w→Bool) :
    (∏i,if v i=d i ∧ v i=c i then (1:Bit) else 0)=if d=v ∧ c=v then 1 else 0 := by
  rw [Fintype.prod_boole]
  have same : (∀i,v i=d i ∧ v i=c i)↔d=v ∧ c=v := by
    exact ⟨fun h => ⟨funext (fun i => (h i).1.symm),funext (fun i => (h i).2.symm)⟩,by rintro ⟨rfl,rfl⟩ i; simp⟩
  simp only [same]

variable [Fintype S] [DecidableEq S]
attribute [local instance] Classical.propDecidable

omit [DecidableEq S] in
theorem all_sites (H:Host E S w) (B:Basis (Fin e) Bit K) (room:e≤2^b) (u:Fin e)
    (outBit:K→ₗ[Bit]Bit) (z:Fin w→K) (x:E→Bool) (d c:Fin w→Bool) (q:Fin (groups w b+1)→State b) :
    (∏s,signal H B room u outBit z (pack x d c q) s)=
      if d=named H x ∧ c=named H x then
        (if good H x then (if q 0=initial room u then chain B room outBit (multiplier z (named H x)) q else 0) else 0) else 0 := by
  classical
  simp only [Site,Fintype.prod_sum_type,Fintype.prod_bool,signal,pack]
  change (∏s,if H.table s (oldPorts H (pack x d c q) s) then (1:Bit) else 0)*
    ((∏i,if named H x i=d i ∧ named H x i=c i then (1:Bit) else 0)*
     ((∏j,entry B room (multiplier z c j) (q j.castSucc) (q j.succ))*
       (outBit (basisValue B room (q (Fin.last _)))*(if q 0=initial room u then 1 else 0))))=_
  rw [tap_check]
  by_cases copiesAgree:d=named H x ∧ c=named H x
  · obtain ⟨rfl,rfl⟩ := copiesAgree
    simp_rw [packed_old]
    rw [Fintype.prod_boole]
    by_cases yes:good H x <;> by_cases startEq:q 0=initial room u <;> simp [good] at yes <;>
      simp [chain,good,yes,startEq]
  · simp [copiesAgree]

theorem binaryRoot [Fintype E] (H:Host E S w) (distinct:Function.Injective H.wire) (B:Basis (Fin e) Bit K)
    (room:e≤2^b) (u:Fin e) (one:B u=1) (outBit:K→ₗ[Bit]Bit) (z:Fin w→K) :
    contract (network H B room u outBit z) (Fin.elim0:Fin 0→Bit)=outBit (contract H z) := by
  classical
  let N := network H B room u outBit z
  have host : contract N (Fin.elim0:Fin 0→Bit)=∑y:Assignment E w b,∏s,signal H B room u outBit z y s := by
    unfold contract
    apply Finset.sum_congr (by ext; simp); intro y _
    rw [weighted_assignment]
    simp_rw [←network_entry H distinct B room u outBit z y]
    rw [Fintype.prod_boole]
    rw [show label N y=∅ by exact Finset.eq_empty_of_forall_notMem (fun i => Fin.elim0 i),Finset.prod_empty]
    by_cases ok:good N y
    · exact (if_pos ok).trans (if_pos ok).symm
    · exact (if_neg ok).trans (if_neg ok).symm
  rw [host,pack_sum]
  simp_rw [all_sites]
  rw [contract,map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (named H x)]
  · rw [Finset.sum_eq_single (named H x)]
    · simp only [and_self,if_true]
      rw [weighted_assignment]
      by_cases ok:good H x
      · simp only [ok,if_true]
        rw [chain_sum B room outBit u one]
        have blocks := groups_product (b := b) z (named H x)
        rw [List.prod_ofFn] at blocks
        rw [blocks,←Finset.prod_filter]; rfl
      · simp [ok]
    · intro c _ different; simp [different]
    · simp
  · intro d _ different; simp [different]
  · simp

end Paper7.NormalBarrier.BitPath

#print axioms Paper7.NormalBarrier.BitPath.binaryRoot
