import Paper7.NormalBarrierBinaryPathSharedWires
import Paper7.NormalBarrierBinaryPathProbability
/-! The added degree-two equalities have one extension per old
assignment. Splitting a common wire gives genuine independent tap
positions for all its named occurrences at linear wire cost. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryPath.Shared
open Fingerprint StatePath BitPath LiteralBasis
open scoped Classical BigOperators
variable {E S:Type} [Fintype E] {w:ℕ} (H:Host E S w)
def raised (p:E×Bool):Seg H×Bool:=if p.2 then (last H p.1,true) else (first H p.1,false)
def allowed:Sites H→Finset (Seg H×Bool)
  | .inl s=>(ports H.endpt s).image (raised H)
  | .inr j=>{(before H j,true),(after H j,false)}
theorem lies (p:Seg H) (b:Bool):(p,b)∈allowed H (ends H p b):=by
  rcases p with ⟨e,j⟩;cases b with
  | false=>
    by_cases h:0<j.val
    · simp only [Shared.ends,dif_pos h,allowed,Finset.mem_insert,Finset.mem_singleton]
      right
      have fits:j.val-1<count H e:=by have:=j.isLt;omega
      let prev:Fin (count H e):=⟨j.val-1,fits⟩
      have equal:j=prev.succ:=Fin.ext (by change j.val=j.val-1+1;omega)
      exact congrArg (fun k:Fin (count H e+1)=>((⟨e,k⟩:Seg H),false)) equal
    · have z:j=0:=Fin.ext (by change j.val=0;omega)
      subst j;rw [show ends H ⟨e,0⟩ false=.inl (H.endpt e false) from ends_first H e]
      exact Finset.mem_image.mpr ⟨(e,false),by simp [ports],rfl⟩
  | true=>
    by_cases h:j.val<count H e
    · simp only [Shared.ends,dif_pos h,allowed,Finset.mem_insert,Finset.mem_singleton]
      exact Or.inl rfl
    · have z:j=Fin.last _:=Fin.ext (by have:=j.isLt;change j.val=count H e;omega)
      subst j;rw [show ends H ⟨e,Fin.last _⟩ true=.inl (H.endpt e true) from ends_last H e]
      exact Finset.mem_image.mpr ⟨(e,true),by simp [ports],rfl⟩
theorem degree (D:ℕ) (old:∀s,(ports H.endpt s).card≤D) (v:Sites H):
    (ports (host H).endpt v).card≤max D 2:=by
  letI : DecidableEq (Sites H):=Classical.decEq _
  have sub:ports (host H).endpt v⊆allowed H v:=by
    intro p hp
    have e:ends H p.1 p.2=v:=(Finset.mem_filter.mp hp).2
    rw [←e];exact lies H p.1 p.2
  apply (Finset.card_le_card sub).trans
  cases v with
  | inl v=>exact Finset.card_image_le.trans ((old v).trans (Nat.le_max_left ..))
  | inr j=>
    change ({(before H j,true),(after H j,false)}:Finset (Seg H×Bool)).card≤_
    have card:=Finset.card_insert_le (before H j,true) {(after H j,false)}
    exact (card.trans_eq (by simp)).trans (Nat.le_max_right ..)

variable [Fintype S] [DecidableEq S] {K':Type} [CommRing K']
theorem contraction (z:Fin w→K'):Fingerprint.contract (host H) z=Fingerprint.contract H z:=by
  classical
  letI : DecidableEq (Seg H):=Classical.decEq _
  simp only [Fingerprint.contract,weighted_assignment,←Finset.sum_filter]
  apply Finset.sum_bij (fun p _=>project H p)
  · intro p hp;have g:good (host H) p:=(Finset.mem_filter.mp hp).2
    have same:=constant_project H p (good_agrees H p g)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(good_constant H _).mp (same.symm ▸ g)⟩
  · intro p hp q hq eq_
    have pg:=good_agrees H p (Finset.mem_filter.mp hp).2
    have qg:=good_agrees H q (Finset.mem_filter.mp hq).2
    exact (constant_project H p pg).symm.trans ((congrArg (constant H) eq_).trans (constant_project H q qg))
  · intro p hp;refine ⟨constant H p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
    exact (good_constant H p).mpr (Finset.mem_filter.mp hp).2
  · intro p hp
    have pg:=good_agrees H p (Finset.mem_filter.mp hp).2
    rw [←same_label H (project H p),constant_project H p pg]

theorem original {M:OwnedLocals.Model E S w} (q:Outlet M) (seed:BinaryPath.Seed w):
    NativeNetwork.contraction (subdivided (graph (host q.host) seed))=
      dual (B w) seed.2 (OwnedLocals.contract M seed.1):=by
  rw [subdivided_root (host q.host) (chosen_injective q.host),contraction,embedded]
def sample {M:OwnedLocals.Model E S w} (q:Outlet M) (x:Coins w):Bit:=
  NativeNetwork.contraction (subdivided (graph (host q.host) (fair w x)))
theorem faithful {M:OwnedLocals.Model E S w} (q:Outlet M) (W:Finset (Finset (Fin w))) (yes:W.Nonempty)
    (odd:∀A∈W,Odd (OwnedLocals.extensions M A).card) (no:∀A∉W,(OwnedLocals.extensions M A).card=0):
    Fintype.card (Coins w)≤4*(funHits (sample q)).card ∧
    64*(Fintype.piFinset (fun _:Fin 3=>funMiss (sample q))).card≤27*Fintype.card (Fin 3→Coins w) ∧
    2*(Fintype.piFinset (fun _:Fin 3=>funMiss (sample q))).card<Fintype.card (Fin 3→Coins w):=
  function_rates M (sample q) (fun z=>original q (fair w z)) W yes odd no
end Paper7.NormalBarrier.BinaryPath.Shared
#print axioms Paper7.NormalBarrier.BinaryPath.Shared.degree
#print axioms Paper7.NormalBarrier.BinaryPath.Shared.original
