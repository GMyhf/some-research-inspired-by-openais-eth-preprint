import Paper7.CircuitBlocksBoundaryPinIndex

namespace Paper7.CircuitBlocks.Boundary.Source
open SharedCircuit TruthCNF

def later (b : ℕ) (f : ℕ→ℕ→Bool) (s j : ℕ):Bool:=(List.range b).any (fun l=>decide (j<l) && f s l)
def linked (O : Owners w g b) (p : Program (Gate (Fin w)) g) (s j : ℕ):=pinned O p s j && later b (pinned O p) s j

theorem later_iff (f : ℕ→ℕ→Bool) (s j : ℕ):later b f s j=true↔∃l:Fin b,j<l.val ∧ f s l.val=true:=by
  simp only [later,List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨i,hi,more,hit⟩;exact ⟨⟨i,hi⟩,more,hit⟩
  · rintro ⟨i,more,hit⟩;exact ⟨i.val,i.isLt,more,hit⟩

theorem increasing (O : Owners w g b) (p : Program (Gate (Fin w)) g) (s : (placement O p).Port):
    StrictMono (fun i:Fin (extra O p s+1)=>(order O p s i).val):=by
  have sort_:(roster O p s).Pairwise (· < ·):=List.Pairwise.filter _ (List.pairwise_lt_finRange b)
  intro i j lt
  exact List.Sorted.rel_get_of_lt sort_ (show finCongr (places O p s) i < finCongr (places O p s) j from lt)

theorem continues (O : Owners w g b) (p : Program (Gate (Fin w)) g) (q : (chain O p).Pin):
    later b (pinned O p) (addr (signal O p q.1)) ((chain O p).block q).val=true↔q.2.val<extra O p q.1:=by
  rw [later_iff]
  rcases q with ⟨s,i⟩
  constructor
  · rintro ⟨j,h,slot⟩;let t:{y:Fin b // y∈roster O p s}:=⟨j,(port_correct O p s j).mp slot⟩
    let next:=(order O p s).symm t
    have get_:(order O p s next).val=j:=congrArg Subtype.val ((order O p s).apply_symm_apply t)
    have more:i<next:=by apply (increasing O p s).lt_iff_lt.mp;change (order O p s i).val<(order O p s next).val;rw [get_];exact h
    have:=next.isLt;change i.val<next.val at more;change i.val<extra O p s;omega
  · intro h;let k:Fin (extra O p s):=⟨i.val,h⟩
    let j:=(order O p s k.succ).val
    refine ⟨j,increasing O p s (show i < k.succ by change i.val < i.val+1;omega),?_⟩
    exact (port_correct O p s j).mpr (order O p s k.succ).property

theorem no_between (O : Owners w g b) (p : Program (Gate (Fin w)) g) (s : (placement O p).Port)
    (i : Fin (extra O p s)) (j : Fin b) (lo:(order O p s i.castSucc).val<j) (hi:j<(order O p s i.succ).val):
    pinned O p (addr (signal O p s)) j.val=false:=by
  apply Bool.eq_false_iff.mpr;intro h
  let v:{l:Fin b // l∈roster O p s}:=⟨j,(port_correct O p s j).mp h⟩
  let z:=(order O p s).symm v
  have at_:(order O p s z).val=j:=congrArg Subtype.val ((order O p s).apply_symm_apply v)
  have a:i.castSucc<z:=by apply (increasing O p s).lt_iff_lt.mp;change (order O p s i.castSucc).val<(order O p s z).val;rwa [at_]
  have b':z < i.succ:=by apply (increasing O p s).lt_iff_lt.mp;change (order O p s z).val<(order O p s i.succ).val;rwa [at_]
  change i.val<z.val at a;change z.val < i.val+1 at b';omega

end Paper7.CircuitBlocks.Boundary.Source
#print axioms Paper7.CircuitBlocks.Boundary.Source.continues
#print axioms Paper7.CircuitBlocks.Boundary.Source.no_between

