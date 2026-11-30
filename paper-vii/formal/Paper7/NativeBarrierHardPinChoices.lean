import Paper7.NativeBarrierHardPinAddresses
import Paper7.NativeBarrierHardPinFormula
import Paper7.NativeBarrierHardPinRAM

namespace Paper7.NativeHardPins.Choices
open CircuitEncoding
def missing (ps:Pins w):List (Fin w):=(List.finRange w).filter (fun i=>(ps i).isNone)
theorem mem_missing (ps:Pins w) (i:Fin w):i∈missing ps ↔ i∈free ps:=by simp [missing,free]
theorem unique (ps:Pins w):(missing ps).Nodup:=(List.nodup_finRange w).filter _
noncomputable def slots (ps:Pins w):Fin (missing ps).length ≃ ↥(free ps) where
  toFun i:=⟨(missing ps).get i,(mem_missing ps _).mp (List.get_mem ..)⟩
  invFun i:=⟨(missing ps).idxOf i.val,List.idxOf_lt_length_iff.mpr ((mem_missing ps _).mpr i.property)⟩
  left_inv i:=Fin.ext (List.idxOf_getElem (unique ps) i.val i.isLt)
  right_inv i:=Subtype.ext (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ((mem_missing ps _).mpr i.property)))
theorem slots_size (ps:Pins w):(missing ps).length=(free ps).card:=by simpa using Fintype.card_congr (slots ps)
theorem missing_le (ps:Pins w):(missing ps).length≤w:=(List.length_filter_le ..).trans (List.length_finRange ..).le

def seed (ps:Pins w):RAM.Bank:=fun n=>if h:n<w then (ps ⟨n,h⟩).getD false else false
theorem fixed_seed (ps:Pins w):Agrees ps (fun i=>(seed ps) i.val):=by intro i b h;simp [seed,i.isLt,h]

def install (m:RAM.Bank):(xs:List (Fin w))→(Fin xs.length→Bool)→RAM.Bank
  | [],_=>m
  | x::xs,a=>install (RAM.store m x.val (a (0:Fin (xs.length+1)))) xs (fun i=>a i.succ)

theorem outside (xs:List (Fin w)) (a:Fin xs.length→Bool) (m:RAM.Bank) (v:Fin w) (h:v∉xs):
    install m xs a v.val=m v.val:=by
  induction xs generalizing m with
  | nil=>rfl
  | cons u us ih=>
    have ne:v.val≠u.val:=fun e=>h (Fin.ext e ▸ List.mem_cons_self)
    change install (RAM.store m u.val (a (0:Fin (us.length+1)))) us (fun i=>a i.succ) v.val=_
    rw [ih _ _ (fun z=>h (List.mem_cons_of_mem _ z)),RAM.store,if_neg ne]

theorem installed (xs:List (Fin w)) (a:Fin xs.length→Bool) (m:RAM.Bank) (u:xs.Nodup):
    ∀i:Fin xs.length,install m xs a (xs.get i).val=a i:=by
  induction xs generalizing m with
  | nil=>intro i;exact i.elim0
  | cons v vs ih=>
    intro i;refine Fin.cases ?_ (fun j=>?_) i
    · change install (RAM.store m v.val (a (0:Fin (vs.length+1)))) vs (fun k=>a k.succ) v.val=a (0:Fin (vs.length+1))
      rw [outside _ _ _ _ (List.nodup_cons.mp u).1,RAM.store,if_pos rfl]
    · exact ih _ _ (List.nodup_cons.mp u).2 j

theorem materialized (ps:Pins w) (a:Fin (missing ps).length→Bool):
    (fun i:Fin w=>install (seed ps) (missing ps) a i.val)=fill ps (a∘(slots ps).symm):=by
  funext i;by_cases h:i∈free ps
  · let t:↥(free ps):=⟨i,h⟩;let j:Fin (missing ps).length:=(slots ps).symm t
    have addr:(missing ps).get j=i:=congrArg Subtype.val ((slots ps).apply_symm_apply t)
    have z:=installed _ a (seed ps) (unique ps) j;rw [addr] at z
    rw [show fill ps (a∘(slots ps).symm) i=(a∘(slots ps).symm) t from fill_free ps (a∘(slots ps).symm) t];exact z
  · have n:i∉missing ps:=fun m=>h ((mem_missing ps _).mp m)
    rw [outside _ _ _ _ n];simp [seed,i.isLt,fill,h]

theorem sum (c:Circuit (Fin w)) (ps:Pins w):
    (∑a:Fin (missing ps).length→Bool,(c.eval (fun i=>install (seed ps) (missing ps) a i.val)).toNat)=count c ps:=by
  simp_rw [materialized]
  let E: (Fin (missing ps).length→Bool) ≃ (↥(free ps)→Bool):=(slots ps).arrowCongr (Equiv.refl Bool)
  exact Fintype.sum_equiv E _ _ (fun _=>rfl)

end Paper7.NativeHardPins.Choices
#print axioms Paper7.NativeHardPins.Choices.materialized
#print axioms Paper7.NativeHardPins.Choices.sum

