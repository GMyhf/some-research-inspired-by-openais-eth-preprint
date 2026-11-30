import Paper7.DegreeThreeXorEdges

/-! An old named-edge Hamiltonian tour using exactly one of the two
replaced edges has one prescribed extension through all eight vertices. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.XorGraph
open Equiv Equiv.Perm
open scoped Classical
variable {V E:Type}

def chosen (a b:E) (mode:Bool):E:=if mode then a else b
def Good (G:Graph V E) (a b:E) (mode:Bool) (t:G.Tour):Prop:=
  t.Uses (chosen a b mode) ∧ ¬t.Uses (chosen a b (!mode))

def encode (a b:E) (e:E):Edges a b:=
  if ha:e=a then .inr 0 else if hb:e=b then .inr 2 else .inl ⟨e,ha,hb⟩

def internal (mode:Bool):Fin 8→Fin 14:=
  if mode then ![4,5,7,8,9,11,1,13] else ![4,3,6,8,9,10,12,13]

def lifted (a b:E) (mode:Bool) (edge:V→E):(V⊕Fin 8)→Edges a b:=
  Sum.elim (fun x=>encode a b (edge x)) (fun i=>.inr (internal mode i))

theorem encode_source (G:Graph V E) (a b e:E):
    (graph G a b).src (encode a b e)=.inl (G.src e):=by
  unfold encode
  split_ifs with ha hb
  · subst e;rfl
  · subst e;rfl
  · rfl

theorem encode_target (G:Graph V E) (a b e:E):
    (graph G a b).dst (encode a b e)=
      if e=a then .inr 0 else if e=b then .inr 7 else .inl (G.dst e):=by
  unfold encode
  split_ifs <;>rfl

theorem internal_source (G:Graph V E) (a b:E) (mode:Bool) (i:Fin 8):
    source G a b (internal mode i)=.inr i:=by
  cases mode <;>fin_cases i <;>rfl

variable [DecidableEq V]

theorem lifted_old (G:Graph V E) (a b:E) (mode:Bool) (t:G.Tour) (good:Good G a b mode t) (x:V):
    (graph G a b).dst (encode a b (t.edge x))=
      Xor.expand t.next (G.src (chosen a b mode)) mode (.inl x):=by
  cases mode with
  | true=>
    change t.Uses a ∧ ¬t.Uses b at good
    change _=Xor.expand t.next (G.src a) true (.inl x)
    by_cases ea:t.edge x=a
    · have xs:=((t.uses_iff x a).mp ea).1
      rw [encode_target,if_pos ea,Xor.expand_old,←xs,if_pos rfl]
      rfl
    · have eb:t.edge x≠b:=fun eq=>good.2 ((t.uses_iff x b).mp eq).2
      have xa:x≠G.src a:=by intro eq;apply ea;rw [eq];exact good.1
      rw [encode_target,if_neg ea,if_neg eb,Xor.expand_old,if_neg xa,t.target]
  | false=>
    change t.Uses b ∧ ¬t.Uses a at good
    change _=Xor.expand t.next (G.src b) false (.inl x)
    have ea:t.edge x≠a:=fun eq=>good.2 ((t.uses_iff x a).mp eq).2
    by_cases eb:t.edge x=b
    · have xs:=((t.uses_iff x b).mp eb).1
      rw [encode_target,if_neg ea,if_pos eb,Xor.expand_old,←xs,if_pos rfl]
      rfl
    · have xb:x≠G.src b:=by intro eq;apply eb;rw [eq];exact good.1
      rw [encode_target,if_neg ea,if_neg eb,Xor.expand_old,if_neg xb,t.target]

theorem lifted_new (G:Graph V E) (a b:E) (mode:Bool) (t:G.Tour) (good:Good G a b mode t) (i:Fin 8):
    target G a b (internal mode i)=
      Xor.expand t.next (G.src (chosen a b mode)) mode (.inr i):=by
  cases mode with
  | true=>
    have h:=Xor.expand_forward t.next (G.src a)
    change t.Uses a ∧ ¬t.Uses b at good
    rw [t.used_target a good.1] at h
    fin_cases i
    · exact h.2.1.symm
    · exact h.2.2.1.symm
    · exact h.2.2.2.2.1.symm
    · exact h.2.2.2.1.symm
    · exact h.2.2.2.2.2.1.symm
    · exact h.2.2.2.2.2.2.1.symm
    · exact h.2.2.2.2.2.2.2.2.symm
    · exact h.2.2.2.2.2.2.2.1.symm
  | false=>
    have h:=Xor.expand_backward t.next (G.src b)
    change t.Uses b ∧ ¬t.Uses a at good
    rw [t.used_target b good.1] at h
    fin_cases i
    · exact h.2.2.2.2.2.2.2.1.symm
    · exact h.2.2.2.2.2.2.2.2.symm
    · exact h.2.2.2.2.2.2.1.symm
    · exact h.2.2.2.2.2.1.symm
    · exact h.2.2.2.1.symm
    · exact h.2.2.2.2.1.symm
    · exact h.2.2.1.symm
    · exact h.2.1.symm

variable [Fintype V]
def generate (G:Graph V E) (a b:E) (mode:Bool) (t:G.Tour) (good:Good G a b mode t):
    (graph G a b).Tour where
  next:=Xor.expand t.next (G.src (chosen a b mode)) mode
  edge:=lifted a b mode t.edge
  source v:=by
    cases v with
    | inl x=>exact (encode_source G a b _).trans (congrArg Sum.inl (t.source x))
    | inr i=>exact internal_source G a b mode i
  target v:=by
    cases v with
    | inl x=>exact lifted_old G a b mode t good x
    | inr i=>exact lifted_new G a b mode t good i
  spanning:=Xor.expand_spans _ _ _ t.spanning

end Paper7.DegreeThreeHamiltonian.XorGraph
#print axioms Paper7.DegreeThreeHamiltonian.XorGraph.generate
