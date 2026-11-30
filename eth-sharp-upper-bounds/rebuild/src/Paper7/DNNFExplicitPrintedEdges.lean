import Paper7.DNNFExplicitCounterProgram
import Paper7.DNNFExplicitFourGenerators

namespace Paper7.DNNF.Explicit.Printed
open CounterBank

abbrev Edge := (ℕ×ℕ)×(ℕ×ℕ)

def atPoint (N x y : ℕ) : List Edge :=
  (if N-1=0 then [] else [((x,y),((x+1)%N,y))]) ++
    ((if N-1=0 then [] else [((x,y),(x,(y+1)%N))]) ++
      ((if y=0 then [] else [((x,y),((x+y)%N,y))]) ++
        (if x=0 then [] else [((x,y),(x,(x+y)%N))])))

def entries (N : ℕ) : List Edge :=
  (List.range N).flatMap fun x=>(List.range N).flatMap (atPoint N x)

def edgeWord (e : Edge) := edgeCode e.1.1 e.1.2 e.2.1 e.2.2

theorem point_code (N x y : ℕ) : (atPoint N x y).flatMap edgeWord=point N x y := by
  unfold atPoint point vertexCode guardedCode Gate.value pointCode
  simp only [Bool.false_eq_true,↓reduceIte]
  split_ifs <;> simp [edgeWord]

theorem graph_code (N : ℕ) : (entries N).flatMap edgeWord=graphCode N := by
  simp only [entries,List.flatMap_assoc,point_code,graphCode]
  rfl

theorem atPoint_length (N x y : ℕ) : (atPoint N x y).length≤4 := by
  unfold atPoint
  split_ifs <;> simp

theorem flat_length {A B : Type} (l : List A) (f : A→List B) (C : ℕ)
    (bound : ∀a∈l,(f a).length≤C) : (l.flatMap f).length≤C*l.length := by
  induction l with
  | nil=>simp
  | cons a l ih=>
    have first:=bound a (by simp)
    have rest:=ih (fun b h=>bound b (by simp [h]))
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    nlinarith

theorem entries_length (N : ℕ) : (entries N).length≤4*(N*N) := by
  have row (x : ℕ) : ((List.range N).flatMap (atPoint N x)).length≤4*N:=by
    simpa only [List.length_range] using flat_length (List.range N) (atPoint N x) 4
      (fun y _=>atPoint_length N x y)
  have bound:=flat_length (List.range N) (fun x=>(List.range N).flatMap (atPoint N x)) (4*N) (fun x _=>row x)
  simpa only [entries,List.length_range,Nat.mul_assoc] using bound

def vertex (N : ℕ) (p : ℕ×ℕ) : Square N := ((p.1:ZMod N),(p.2:ZMod N))
def edge (N : ℕ) (e : Edge) : Square N×Square N := (vertex N e.1,vertex N e.2)

theorem shift_loop (N x : ℕ) (hx : x<N) : (x+1)%N=x↔N=1 := by
  by_cases eq:x+1=N
  · rw [eq,Nat.mod_self]
    omega
  · have low:x+1<N:=by omega
    rw [Nat.mod_eq_of_lt low]
    omega

theorem shear_loop (N x y : ℕ) (hx : x<N) (hy : y<N) : (x+y)%N=x↔y=0 := by
  by_cases low:x+y<N
  · rw [Nat.mod_eq_of_lt low]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : N≤x+y),Nat.mod_eq_of_lt (by omega : x+y-N<N)]
    omega

theorem vertex_eq (N : ℕ) [NeZero N] (a b : ℕ×ℕ)
    (ha : a.1<N ∧ a.2<N) (hb : b.1<N ∧ b.2<N) : vertex N a=vertex N b↔a=b := by
  constructor
  · intro h
    have h1:=congrArg (fun p : Square N=>p.1.val) h
    have h2:=congrArg (fun p : Square N=>p.2.val) h
    simp only [vertex,ZMod.val_natCast,Nat.mod_eq_of_lt ha.1,Nat.mod_eq_of_lt ha.2,
      Nat.mod_eq_of_lt hb.1,Nat.mod_eq_of_lt hb.2] at h1 h2
    exact Prod.ext h1 h2
  · rintro rfl
    rfl

def tags : List (Bool⊕Bool) := [.inr true,.inr false,.inl true,.inl false]

theorem tags_complete (j : Bool⊕Bool) : j∈tags := by cases j with
  | inl b=>cases b <;> simp [tags]
  | inr b=>cases b <;> simp [tags]

theorem point_actions (N : ℕ) (x y : ℕ) :
    vertex N ((x+1)%N,y)=fourGenerator N (.inr true) (vertex N (x,y)) ∧
    vertex N (x,(y+1)%N)=fourGenerator N (.inr false) (vertex N (x,y)) ∧
    vertex N ((x+y)%N,y)=fourGenerator N (.inl true) (vertex N (x,y)) ∧
    vertex N (x,(x+y)%N)=fourGenerator N (.inl false) (vertex N (x,y)) := by
  simp [vertex,fourGenerator,shiftEquiv,shift,outwardEquiv,outwardM,rotateM,unrotateM,shearM]

#print axioms graph_code
#print axioms vertex_eq
#print axioms point_actions
end Paper7.DNNF.Explicit.Printed
