import Paper7.WilliamsHierarchyCore
import Paper7.WilliamsHierarchyClock

/-! The delayed diagonal is realized on physical nondeterministic
two-track machines. For every candidate and eventual clock cutoff
the same description is padded past the cutoff before the chain starts. -/
noncomputable section
namespace Paper7.WilliamsHierarchy
open WordSimulation.MultiTape CircuitLanguages ReductionLanguages NativeDfsControl NativeDfsControl.Files Filter
open scoped Topology
theorem projection:∃value:Word→Bool,NE (projected value) ∧ ∀u:Check,value u.disk=u.answer:=by
  obtain ⟨P,o,A,e,prep⟩:=prepare
  obtain ⟨V,B,f,value,exec,legal⟩:=Verifier.actual
  let u:Pipeline:=⟨P,o,V⟩
  obtain ⟨K,bound⟩:=exponentialCap A e B f
  refine ⟨value,⟨K,u.combined,of_stream u.combined value _ ?_⟩,legal⟩
  intro x;obtain ⟨first,ht,ready⟩:=prep x
  obtain ⟨s,_,go⟩:=u.reach x first _ ready value B f exec
  refine ⟨s,?_⟩;intro b;obtain ⟨t,time_,halt_,reg⟩:=go b
  have fit:first≤A*(x.length+2^(x.length+1)+1)^e:=ht
  have price:=bound x.length
  refine ⟨t,time_.trans (le_trans ?_ price),halt_,reg⟩;unfold block;omega

theorem projected_word (value:Word→Bool) (x:Word):projected value (Fields.word x) ↔
    ∃v:Fin (block x)→Bool,value (medium x (List.ofFn v))=true:=by
  unfold projected;rw [Fields.bits_word]

namespace Track
def probe (c:Track) (j:ℕ) (v:Fin (block (c.word j))→Bool):Check:=
  ⟨c,j,List.ofFn v,List.length_ofFn⟩
theorem next (value:Word→Bool) (legal:∀u:Check,value u.disk=u.answer) (c:Track) (j:ℕ) (before:j<c.end_):
    projected value (Fields.word (c.word j)) ↔ c.p.acceptsWithin (Fields.word (c.word (j+1))) (2^(c.word (j+1)).length):=by
  rw [projected_word]
  have len:block (c.word j)=2^(c.word (j+1)).length:=by rw [c.successor,List.length_append];rfl
  have same (v:Fin (block (c.word j))→Bool):value (medium (c.word j) (List.ofFn v))=
      decide (c.p.accepts (Fields.word (c.word (j+1))) (List.ofFn v)):=by
    have h:=legal (c.probe j v)
    dsimp only [probe,Check.answer,Check.disk,Check.x] at h
    rw [if_neg before.ne] at h
    exact h
  let target:=Fields.word (c.word (j+1))
  have base: (∃v:Fin (block (c.word j))→Bool,value (medium (c.word j) (List.ofFn v))=true) ↔
      c.p.acceptsWithin target (block (c.word j)):=by
    unfold Program.acceptsWithin
    exact exists_congr (fun v=>Iff.trans (iff_of_eq (congrArg (·=true) (same v))) (iff_of_eq decide_eq_true_eq))
  exact base.trans (iff_of_eq (congrArg (c.p.acceptsWithin target) len))
theorem final (value:Word→Bool) (legal:∀u:Check,value u.disk=u.answer) (c:Track):
    projected value (Fields.word (c.word c.end_)) ↔ ¬c.p.acceptsWithin (Fields.word c.home) c.end_:=by
  rw [projected_word]
  have same (v:Fin (block (c.word c.end_))→Bool):value (medium (c.word c.end_) (List.ofFn v))=
      !decide (c.p.acceptsWithin (Fields.word c.home) c.end_):=by
    have h:=legal (c.probe c.end_ v)
    dsimp only [probe,Check.answer,Check.disk,Check.x,Check.saved] at h
    rw [if_pos rfl] at h
    exact h
  constructor
  · rintro ⟨v,h⟩ yes;rw [same,decide_eq_true yes] at h;exact Bool.noConfusion h
  · intro no;refine ⟨fun _=>false,?_⟩;rw [same,decide_eq_false no];rfl
end Track

theorem clock_word (p:Program) (L:Language) (T:ℕ→ℕ) (dec:p.Decides L T) (x:Word)
    (cap:T x.length≤2^x.length):p.acceptsWithin (Fields.word x) (2^x.length)↔L (Fields.word x):=by
  apply largerClock p L T dec
  change T x.length≤2^x.length
  exact cap

theorem chain (value:Word→Bool) (legal:∀u:Check,value u.disk=u.answer) (c:Track)
    (yes:∀j:ℕ,c.p.acceptsWithin (Fields.word (c.word j)) (2^(c.word j).length)↔
       projected value (Fields.word (c.word j))):False:=by
  let q:=fun j=>projected value (Fields.word (c.word j))
  have links (j:ℕ) (lt_:j<c.end_):q j↔q (j+1):=(c.next value legal j lt_).trans (yes (j+1))
  have connected (j:ℕ) (small:j≤c.end_):q 0↔q j:=by
    induction j with|zero=>rfl|succ j ih=>exact (ih (Nat.le_of_succ_le small)).trans (links j (Nat.lt_of_succ_le small))
  have anti:q c.end_↔¬q 0:=(c.final value legal).trans (not_congr (yes 0))
  exact iff_not_self ((connected _ le_rfl).trans anti)

theorem diagonal (value:Word→Bool) (legal:∀u:Check,value u.disk=u.answer):
    ¬∃p:Program,∃T:ℕ→ℕ,p.Decides (projected value) T ∧ ∀ᶠn:ℕ in atTop,T n≤2^n:=by
  rintro ⟨p,T,dec,limit⟩;obtain ⟨cut,bound⟩:=eventually_atTop.mp limit
  let c:Track:=⟨p,List.replicate cut false⟩
  have start:cut≤c.home.length:=by simp only [c,Track.home,Track.word,Track.stem,NativeDfsLeaf.Product.pair_size,List.length_replicate];omega
  apply chain value legal c
  intro j
  have high:cut≤(c.word j).length:=start.trans ((Nat.le_add_right ..).trans_eq (c.length j).symm)
  exact clock_word p (projected value) T dec (c.word j) (bound (c.word j).length high)

theorem nondeterministic_time_hierarchy:∃L:Language,NE L ∧
    ¬∃p:Program,∃T:ℕ→ℕ,p.Decides L T ∧ ∀ᶠn:ℕ in atTop,T n≤2^n:=by
  obtain ⟨value,upper,legal⟩:=projection;exact ⟨projected value,upper,diagonal value legal⟩
end Paper7.WilliamsHierarchy
#print axioms Paper7.WilliamsHierarchy.nondeterministic_time_hierarchy
