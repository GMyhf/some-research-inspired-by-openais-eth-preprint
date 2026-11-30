import Paper7.QuantumDateMarks

/-! A bounded date scan finds the first later mark, with a unique
side even for repeated gates on the same two wires. Its target number
is exactly the segment endpoint of the original amplitude network. -/
noncomputable section
namespace Paper7.QuantumEndpointFile
open QuantumGates QuantumFrontier QuantumCircuit QuantumNetwork QuantumIncidenceBank
def Next (gs:List (Gate n)) (t d:ℕ) (i:Fin n):Prop:=t<d ∧ active gs d i ∧ ∀k,t<k→k<d→¬active gs k i
def Choice (gs:List (Gate n)) (t:ℕ) (i:Fin n) (c:ℕ):Prop:=
  ((∀d,t<d→¬active gs d i) ∧ c=3*stages gs+i.val) ∨
  ∃d s,Next gs t d i ∧ mark gs d s i.val=true ∧ c=slot (stages (gs.take d)) s
theorem active_lt (gs:List (Gate n)) (t:ℕ) (i:Fin n) (h:active gs t i):t<gs.length:=by
  obtain ⟨s,m⟩:=h;by_contra ng;simp [mark,ng] at m
theorem one_side (gs:List (Gate n)) (t:ℕ) (i:Fin n) {a b:Bool}
    (first:mark gs t a i.val=true) (other:mark gs t b i.val=true):a=b:=by
  have small:=active_lt gs t i ⟨a,first⟩
  simp only [mark,dif_pos small] at first other
  cases g:gs[t] with
  | single=>simp [g,touched] at first
  | double j k d v=>
    rw [g,touched,decide_eq_true_eq] at first other
    cases a <;>cases b <;>simp_all only [↓reduceIte,Bool.false_eq_true,Fin.val_inj]
    all_goals exact d (Fin.ext (by omega))
theorem next_unique (gs:List (Gate n)) (t:ℕ) (i:Fin n) {a b:ℕ} (f:Next gs t a i) (g:Next gs t b i):a=b:=by
  rcases lt_trichotomy a b with lt|eq|gt
  · exact False.elim (g.2.2 a f.1 lt f.2.1)
  · exact eq
  · exact False.elim (f.2.2 b g.1 gt g.2.1)
theorem choice_unique (gs:List (Gate n)) (t:ℕ) (i:Fin n) {a b:ℕ} (p:Choice gs t i a) (q:Choice gs t i b):a=b:=by
  rcases p with ⟨lastA,a_⟩|⟨d,s,nextA,markA,a_⟩ <;> rcases q with ⟨lastB,b_⟩|⟨k,r,nextB,markB,b_⟩
  · exact a_.trans b_.symm
  · exact False.elim (lastA _ nextB.1 nextB.2.1)
  · exact False.elim (lastB _ nextA.1 nextA.2.1)
  · have same:=next_unique gs t i nextA nextB;subst k
    have side:=one_side gs d i markA markB;subst r;exact a_.trans b_.symm
theorem event_side (p v:List (Gate n)) (a b:Fin n) (h:a≠b) (g:Double) (s:Bool):
    mark (record p v a b h g) p.length s (name s a b).val=true:=by
  rw [record,at_event,touched];cases s <;>simp [name]
theorem same_vertex {gs ks:List (Gate n)} (h:gs=ks) (x z:Basis n) (side:Bool)
    (e:Fin (4*stages gs)) (f:Fin (4*stages ks)) (id_:e.val=f.val):
    (endpoint gs x z side e).val=(endpoint ks x z side f).val:=by
  subst ks;rw [Fin.ext id_]
theorem outcome (u v:List (Gate n)) (x z:Basis n) (a b:Fin n) (h:a≠b) (g:Double) (s:Bool):
    let gs:=record u v a b h g;let i:=name s a b
    ∀e:Fin (4*stages gs),e.val=port_ (stages u) s true→Choice gs u.length i (endpoint gs x z false e).val:=by
  intro gs i e eq
  let gate0:=Gate.double a b h g;let start:=u++[gate0]
  have lstart:start.length=u.length+1:=by simp [start]
  rcases first_touch v i with stop|⟨gap,rest,a',b',h',g',s',split_,idle,same⟩
  · refine Or.inl ⟨?_,last_ u v x z a b h g s stop e eq⟩
    intro d lt act;have inside:=active_lt gs d i act
    have as_:gs=start++v++[]:=by simp [gs,record,start,gate0]
    have q:=((quiet_dates start v [] i).mp stop) d (by omega) (by rw [as_,List.append_nil,List.length_append] at inside;exact inside)
    exact q (as_ ▸ act)
  · let pre:=record u gap a b h g;let k:=pre.length;let gate1:=Gate.double a' b' h' g'
    have decomp:gs=record pre rest a' b' h' g':=by simp only [gs,pre,record,split_,List.append_assoc,List.cons_append]
    have take_:gs.take k=pre:=by rw [decomp];exact List.take_left
    have marks:mark gs k s' i.val=true:=by rw [decomp,←same];exact event_side pre rest a' b' h' g' s'
    have lk:k=start.length+gap.length:=by simp [k,pre,start,record];omega
    have quiet_:∀d,u.length<d→d<k→¬active gs d i:=by
      have as_:gs=start++gap++gate1::rest:=by simp [decomp,record,pre,start,gate0,gate1]
      intro d lo hi;rw [as_];exact (quiet_dates start gap (gate1::rest) i).mp idle d (by omega) (by omega)
    refine Or.inr ⟨k,s',⟨by omega,⟨s',marks⟩,quiet_⟩,marks,?_⟩
    rw [take_];let e':Fin (4*stages (record pre rest a' b' h' g')):=⟨e.val,by rw [←decomp];exact e.isLt⟩
    have target:=next_ u gap rest x z a b a' b' h h' g g' s s' idle same e' eq
    exact (same_vertex decomp x z false e e' rfl).trans target
#print axioms outcome
end Paper7.QuantumEndpointFile
end
