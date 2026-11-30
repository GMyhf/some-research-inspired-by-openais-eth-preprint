import Paper7.CircuitOracleCompactDenseCircuit

namespace Paper7.CircuitLanguages.Relativized.Gates.CompactFile
open SharedCircuit Preparation

def rename (D : List (Fin w)) (u : ℕ):ℕ:=if h:u<w then D.idxOf ⟨u,h⟩ else D.length+(u-w)
def rewrite (b : ℕ) (D : List (Fin w)):Token→Word
  | .literal bits=>bits
  | .pointer bits=>CircuitEncoding.Code.field b (rename D (Bounded.value bits 0))
  | .unused _=>CircuitEncoding.Code.field b 0

theorem literal (D : List (Fin w)) (b : ℕ) (bs : Word):rewrite b D (.literal bs)=bs:=rfl
theorem dummy (D : List (Fin w)) (B b : ℕ):rewrite b D (zero B)=CircuitEncoding.Code.field b 0:=rfl

theorem wire (D : List (Fin w)) (a : CircuitEncoding.Wire (Fin w) n) (used:∀i,a=.inl i→i∈D):
    rename D (CircuitEncoding.Code.address a)=CircuitEncoding.Code.address (CircuitEncoding.renameInput D a used):=by
  cases a with
  | inl i=>simp only [rename,CircuitEncoding.Code.address,CircuitEncoding.renameInput,CircuitEncoding.address,dif_pos i.isLt]
  | inr j=>simp [rename,CircuitEncoding.Code.address,CircuitEncoding.renameInput,Nat.not_lt.mpr (Nat.le_add_right ..)]
theorem pointer (B b : ℕ) (D : List (Fin w)) (a : CircuitEncoding.Wire (Fin w) n) (used:∀i,a=.inl i→i∈D) (cap:w+n≤2^B):
    rewrite b D (ptr B a)=CircuitEncoding.Code.field b (CircuitEncoding.Code.address (CircuitEncoding.renameInput D a used)):=by
  rw [ptr,rewrite,Counter.CircuitScan.field_number B _ ((CircuitEncoding.Code.address_lt a).trans_le cap),wire D a used]

theorem routed_arg (B b : ℕ) (D : List (Fin w)) (a : Arg w n) (used:∀i,Coordinates.name a=some i→i∈D) (cap:w+n≤2^B):
    (arg B a).flatMap (rewrite b D)=File.arg b (Coordinates.arg D a used):=by
  rcases a with bit|a
  · rfl
  · have named (i : Fin w) (eq:a=.inl i):i∈D:=used i (by rw [eq];rfl)
    simp only [arg,List.flatMap_cons,List.flatMap_nil,List.append_nil,literal]
    rw [pointer B b D a named cap]
    cases a <;>rfl

theorem routed_gate (B b : ℕ) (D : List (Fin w)) (g : Op w n) (used:∀i∈Coordinates.names g,i∈D) (cap:w+n≤2^B):
    (gate B g).flatMap (rewrite b D)=File.gate b (Coordinates.gate D g used):=by
  cases g with
  | ordinary g=>
    have port (v : CircuitEncoding.Wire (Fin w) n) (h:v∈g.parents):
        rewrite b D (ptr B v)=CircuitEncoding.Code.field b (CircuitEncoding.Code.address
          (CircuitEncoding.renameInput D v (fun i eq=>used i ((CircuitEncoding.names_gate g i).mpr (eq ▸ h))))) :=pointer B b D v _ cap
    cases g with
    | constant tag=>simp only [gate,ordinary,List.flatMap_cons,List.flatMap_nil,List.append_nil,literal,dummy];rfl
    | unary f a=>
      have pa:=port a (by simp [CircuitEncoding.Op.parents])
      simp only [gate,ordinary,List.flatMap_cons,List.flatMap_nil,List.append_nil,literal,dummy]
      rw [pa];rfl
    | binary f a a'=>
      have pa:=port a (by simp [CircuitEncoding.Op.parents])
      have pb:=port a' (by simp [CircuitEncoding.Op.parents])
      simp only [gate,ordinary,List.flatMap_cons,List.flatMap_nil,List.append_nil,literal]
      rw [pa,pb];rfl
  | ask ps=>
    let act:=fun a : {v // v∈ps}=>Coordinates.arg D a.val (fun i h=>used i (List.mem_filterMap.mpr ⟨a.val,a.property,h⟩))
    change (true::Fields.unary ps.length)++(ps.flatMap (arg B)).flatMap (rewrite b D)=true::(Fields.unary (ps.attach.map act).length++(ps.attach.map act).flatMap (File.arg b))
    simp only [List.flatMap_assoc,List.length_map,List.length_attach,List.cons_append,List.cons.injEq,true_and,List.append_right_inj]
    simp only [List.flatMap_map]
    have per (a : {v // v∈ps}):(arg B a.val).flatMap (rewrite b D)=File.arg b (act a):=routed_arg B b D _ _ cap
    simpa only [List.flatMap_subtype,List.unattach_attach] using congrArg (fun f=>ps.attach.flatMap f) (funext per)

end Paper7.CircuitLanguages.Relativized.Gates.CompactFile
#print axioms Paper7.CircuitLanguages.Relativized.Gates.CompactFile.routed_gate



