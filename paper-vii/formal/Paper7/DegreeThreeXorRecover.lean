import Paper7.DegreeThreeXorGenerate

/-! Recover the old named-edge tour from a real gadget tour. All old
edge choices and the unique eight-vertex path are retained exactly. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.XorGraph
open Equiv Equiv.Perm
open scoped Classical
variable {V E:Type}

def Absent (G:Graph V E) (a b:E) (mode:Bool) (t:(graph G a b).Tour):Prop:=
  if mode then t.next (.inl (G.src b))≠.inr 7 else t.next (.inl (G.src a))≠.inr 0

theorem encode_decoded (G:Graph V E) (a b:E) (different:a≠b) (t:(graph G a b).Tour) (x:V):
    encode a b (decode a b (t.edge (.inl x)))=t.edge (.inl x):=by
  rcases old_source G a b _ x (t.source _) with ⟨e,eq,_⟩|⟨eq,_⟩|⟨eq,_⟩
  · rw [eq];simp [decode,encode,e.property.1,e.property.2]
  · rw [eq];simp [decode,encode]
  · rw [eq];simp [decode,encode,different.symm]

variable [DecidableEq V]

theorem decode_target (G:Graph V E) (a b:E) (mode:Bool) (t:(graph G a b).Tour) (p:Perm V)
    (chosen_edge:p (G.src (chosen a b mode))=G.dst (chosen a b mode))
    (same:Xor.expand p (G.src (chosen a b mode)) mode=t.next) (absent:Absent G a b mode t) (x:V):
    G.dst (decode a b (t.edge (.inl x)))=p x:=by
  rcases old_source G a b _ x (t.source _) with ⟨e,eq,src⟩|⟨eq,src⟩|⟨eq,src⟩
  · rw [eq]
    have h:=t.target (.inl x)
    rw [eq] at h
    change Sum.inl (G.dst e.val)=t.next (.inl x) at h
    rw [←same,Xor.expand_old] at h
    by_cases xe:x=G.src (chosen a b mode)
    · rw [if_pos xe] at h
      cases h
    · rw [if_neg xe] at h
      exact Sum.inl.inj h
  · rw [eq]
    cases mode with
    | true=>
      change G.dst a=p x
      rw [←src]
      exact chosen_edge.symm
    | false=>
      have h:=t.target (.inl x)
      rw [eq] at h
      apply False.elim
      apply absent
      rw [src]
      exact h.symm
  · rw [eq]
    cases mode with
    | false=>
      change G.dst b=p x
      rw [←src]
      exact chosen_edge.symm
    | true=>
      have h:=t.target (.inl x)
      rw [eq] at h
      apply False.elim
      apply absent
      rw [src]
      exact h.symm

def recover (G:Graph V E) (a b:E) (mode:Bool) (t:(graph G a b).Tour) (p:Perm V)
    (tour:p.IsCycleOn Set.univ)
    (chosen_edge:p (G.src (chosen a b mode))=G.dst (chosen a b mode))
    (same:Xor.expand p (G.src (chosen a b mode)) mode=t.next) (absent:Absent G a b mode t):G.Tour where
  next:=p
  edge x:=decode a b (t.edge (.inl x))
  source:=decode_source G a b t
  target:=decode_target G a b mode t p chosen_edge same absent
  spanning:=tour

theorem recover_good (G:Graph V E) (a b:E) (different:a≠b) (mode:Bool) (t:(graph G a b).Tour) (p:Perm V)
    (tour:p.IsCycleOn Set.univ)
    (chosen_edge:p (G.src (chosen a b mode))=G.dst (chosen a b mode))
    (same:Xor.expand p (G.src (chosen a b mode)) mode=t.next) (absent:Absent G a b mode t):
    Good G a b mode (recover G a b mode t p tour chosen_edge same absent):=by
  cases mode with
  | true=>
    constructor
    · have used:t.Uses (.inr 0):=(used_new G a b t 0).mpr (by
        change t.next (.inl (G.src a))=.inr 0
        rw [←same,Xor.expand_old]
        simp [chosen,Xor.order])
      change decode a b (t.edge (.inl (G.src a)))=a
      change t.edge (.inl (G.src a))=.inr 0 at used
      rw [used];rfl
    · intro used
      change decode a b (t.edge (.inl (G.src b)))=b at used
      rcases old_source G a b _ (G.src b) (t.source _) with ⟨e,eq,_⟩|⟨eq,_⟩|⟨eq,_⟩
      · rw [eq] at used;exact e.property.2 used
      · rw [eq] at used;exact different used
      · have h:=t.target (.inl (G.src b));rw [eq] at h
        exact absent h.symm
  | false=>
    constructor
    · have used:t.Uses (.inr 2):=(used_new G a b t 2).mpr (by
        change t.next (.inl (G.src b))=.inr 7
        rw [←same,Xor.expand_old]
        simp [chosen,Xor.order])
      change decode a b (t.edge (.inl (G.src b)))=b
      change t.edge (.inl (G.src b))=.inr 2 at used
      rw [used];rfl
    · intro used
      change decode a b (t.edge (.inl (G.src a)))=a at used
      rcases old_source G a b _ (G.src a) (t.source _) with ⟨e,eq,_⟩|⟨eq,_⟩|⟨eq,_⟩
      · rw [eq] at used;exact e.property.1 used
      · have h:=t.target (.inl (G.src a));rw [eq] at h
        exact absent h.symm
      · rw [eq] at used;exact different used.symm

variable [Fintype V]

theorem recovered (G:Graph V E) (a b:E) (different:a≠b) (mode:Bool) (t:(graph G a b).Tour) (p:Perm V)
    (tour:p.IsCycleOn Set.univ)
    (chosen_edge:p (G.src (chosen a b mode))=G.dst (chosen a b mode))
    (same:Xor.expand p (G.src (chosen a b mode)) mode=t.next) (absent:Absent G a b mode t):
    generate G a b mode (recover G a b mode t p tour chosen_edge same absent)
      (recover_good G a b different mode t p tour chosen_edge same absent)=t:=by
  let old:=recover G a b mode t p tour chosen_edge same absent
  let new:=generate G a b mode old (recover_good G a b different mode t p tour chosen_edge same absent)
  have next:new.next=t.next:=same
  apply Graph.Tour.ext
  funext v
  cases v with
  | inl x=>exact encode_decoded G a b different t x
  | inr i=>
    apply (new_only G a b (t.edge (.inr i)) (internal mode i) ?_ ?_).symm
    · exact (t.source _).trans (internal_source G a b mode i).symm
    · exact (t.target _).trans ((congrFun (congrArg Equiv.toFun next) (.inr i)).symm.trans (new.target _).symm)

end Paper7.DegreeThreeHamiltonian.XorGraph
#print axioms Paper7.DegreeThreeHamiltonian.XorGraph.recovered
