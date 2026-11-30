import Paper7.WordMemoryCachedAIGShape
import Paper7.WordMultiTapeFlatBlock

/-! The numerical columns lower to the exact addressed Boolean rows of
the original comparator, including all original gate-variable slots. -/
namespace Paper7.WordSimulation.Bitonic.PublicAIG
open Std Std.Sat MultiTape MultiTape.Flat MultiTape.Interpreter

def rowOf (p : α→Sig) (base i : ℕ) : AIG.Decl α→Row
  | .false=>constantRow (base+i) false
  | .atom a=>binaryRow (base+i) (fun b _=>b) (p a) (p a)
  | .gate l r=>binaryRow (base+i) (· && ·) ⟨base+l.gate,l.invert⟩ ⟨base+r.gate,r.invert⟩

def addressed (p : α→Sig) (base start : ℕ) (ds : List (AIG.Decl α)):List Row:=
  ds.mapIdx (fun i=>rowOf p base (start+i))

theorem addressed_append (p : α→Sig) (b s : ℕ) (ds es : List (AIG.Decl α)):
    addressed p b s (ds++es)=addressed p b s ds++addressed p b (s+ds.length) es:=by
  simp only [addressed,List.mapIdx_append]
  congr 1;congr 1;funext i;rw [show s+(i+ds.length)=s+ds.length+i by omega]

theorem prefix_addressed {n : ℕ} (G : AIG (Fin n)) (p : Fin n→Sig) (base s : ℕ) (room:s≤G.decls.size):
    prefixRows (aigGate G p base) s room=addressed p base 0 (G.decls.toList.take s):=by
  induction s with
  | zero=>rfl
  | succ s ih=>
    have h:s<G.decls.toList.length:=by simpa using room
    rw [prefixRows,ih (by omega),List.take_succ_eq_append_getElem h,addressed_append]
    simp only [Nat.zero_add,List.length_take,Nat.min_eq_left (Nat.le_of_lt h),addressed,List.mapIdx_singleton]
    congr 1
    apply congrArg (fun x=>[x])
    change aigGate G p base ⟨s,_⟩=rowOf p base s G.decls[s]
    unfold aigGate
    cases hdecl:G.decls[s] <;>rfl

theorem column_rows (w j : ℕ) (room:j≤w) (p : Fin (w+w)→Sig) (base : ℕ):
    addressed p base 0 (columns w j).nodes.toList=
      addressed p base 0 (atomGraph (w+w)).nodes.toList++
      (List.range j).flatMap (fun i=>addressed p base (begin_ w i) (segment w i)):=by
  induction j with
  | zero=>simp [columns]
  | succ j ih=>
    rw [append_column w j (by omega),addressed_append,ih (by omega),List.range_succ]
    simp only [Array.length_toList,Nat.zero_add,(invariant w j (by omega)).size,
      List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]

def table (w base : ℕ) (p : Fin (w+w)→Sig):=
  addressed p base 0 (atomGraph (w+w)).nodes.toList++
    (List.range w).flatMap (fun i=>addressed p base (begin_ w i) (segment w i))

theorem lowered (w : ℕ) {I : Type} (l r : Fin w→I) (pin_ : I→Sig) (base : ℕ):
    (lower (Extra.compare l r) pin_ base).body=table w base (pin_ ∘ Fin.addCases l r) ∧
    (lower (Extra.compare l r) pin_ base).out ()=⟨base+(7*w-1),false⟩:=by
  let M:=original w
  let p:=pin_ ∘ Fin.addCases l r
  have shape:=exact_shape w
  constructor
  · change prefixRows (aigGate M.aig p base) M.aig.decls.size le_rfl=_
    rw [prefix_addressed,List.take_of_length_le (by simp),shape.1]
    rw [show listing w=(columns w w).nodes.toList from (prefix_list w w le_rfl).symm]
    exact column_rows w w le_rfl p base
  · have id_:=congrArg Prod.fst shape.2.2
    have sign:=congrArg Prod.snd shape.2.2
    change (original w).ref.gate=7*w-1 at id_
    change (original w).ref.invert=false at sign
    change Sig.mk (base+(original w).ref.gate) (original w).ref.invert=_
    rw [id_,sign]

end Paper7.WordSimulation.Bitonic.PublicAIG
#print axioms Paper7.WordSimulation.Bitonic.PublicAIG.lowered
