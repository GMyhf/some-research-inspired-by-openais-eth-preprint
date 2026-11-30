import Paper7.CircuitOracleCompactMarkCells

namespace Paper7.CircuitLanguages.Relativized.WitnessSearch
open Gates Counter.MarkScan CircuitEncoding.Code SharedCircuit

theorem leading_zero (B a : ℕ) (fit:a<2^B):field (B+1) a=false::field B a:=by
  rw [CircuitEncoding.Code.field,List.ofFn_succ]
  simp only [FiniteThreshold.digits,Fin.cases_zero,Fin.cases_succ,decide_eq_false (by omega:¬2^B≤a),Nat.mod_eq_of_lt fit]
  rfl

def widen (e : Entry):Word:=match e.1 with | .live | .dummy=>[false,e.2] | _=>[e.2]
theorem plain (s : Word): (plainCells .literal s).flatMap widen=s:=by
  induction s with | nil=>rfl | cons a s ih=>change a::((plainCells .literal s).flatMap widen)=a::s;rw [ih]
theorem following (s : Word):(plainCells .rest s).flatMap widen=s:=by
  induction s with | nil=>rfl | cons a s ih=>change a::((plainCells .rest s).flatMap widen)=a::s;rw [ih]
theorem field_added (m : Mark) (t : Word) (ne:t≠[]) (kind:m=.live ∨ m=.dummy):
    (fieldCells m t).flatMap widen=false::t:=by
  cases t with
  | nil=>contradiction
  | cons b s=>rcases kind with rfl|rfl <;>change false::b::((plainCells .rest s).flatMap widen)=false::b::s <;>rw [following]

theorem pointer (B : ℕ) (w : CircuitEncoding.Wire (Fin u) n) (pos:0<B) (fit:u+n≤2^B):
    (tokenCells (CompactFile.ptr B w)).flatMap widen=field (B+1) (address w):=by
  rw [leading_zero _ _ ((address_lt w).trans_le fit)]
  apply field_added _ _ _ (Or.inl rfl)
  intro eq;have h:=congrArg List.length eq;rw [field_length] at h;simp at h;omega

theorem zero (B : ℕ) (pos:0<B):(tokenCells (CompactFile.zero B)).flatMap widen=field (B+1) 0:=by
  rw [leading_zero _ _ (Nat.two_pow_pos _)]
  apply field_added _ _ _ (Or.inr rfl)
  intro eq;have h:=congrArg List.length eq;rw [field_length] at h;simp at h;omega

theorem lit (s : Word):(tokenCells (.literal s)).flatMap widen=s:=plain s

theorem argument (B : ℕ) (p : Arg w n) (pos:0<B) (fit:w+n≤2^B):
    ((CompactFile.arg B p).flatMap tokenCells).flatMap widen=File.arg (B+1) p:=by
  cases p with
  | inl b=>rfl
  | inr i=>simp only [CompactFile.arg,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.flatMap_append,
      lit,pointer B i pos fit,File.arg,List.singleton_append]

theorem arguments (B : ℕ) (ps : List (Arg w n)) (pos:0<B) (fit:w+n≤2^B):
    ((ps.flatMap (CompactFile.arg B)).flatMap tokenCells).flatMap widen=ps.flatMap (File.arg (B+1)):=by
  induction ps with
  | nil=>rfl
  | cons p ps ih=>rw [List.flatMap_cons,List.flatMap_append,List.flatMap_append,argument _ p pos fit,ih,List.flatMap_cons]

theorem gate (B : ℕ) (o : Op w n) (pos:0<B) (fit:w+n≤2^B):
    ((CompactFile.gate B o).flatMap tokenCells).flatMap widen=File.gate (B+1) o:=by
  cases o with
  | ordinary g=>cases g <;>simp only [CompactFile.gate,CompactFile.ordinary,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.flatMap_append,lit,pointer _ _ pos fit,zero _ pos,File.gate,put,List.cons_append,List.nil_append]
  | ask ps=>
    rw [CompactFile.gate,List.flatMap_cons,List.flatMap_append,lit,arguments B ps pos fit,File.gate,List.cons_append]

theorem records (B : ℕ) (p : Program (Op w) n) (pos:0<B) (fit:w+n≤2^B):
    ((CompactFile.groups B p).flatten.flatMap tokenCells).flatMap widen=File.records (B+1) p:=by
  induction p with
  | empty=>rfl
  | push p op ih=>
    rw [CompactFile.groups,List.flatten_cons,List.flatMap_append,List.flatMap_append,gate B op pos (by omega),ih (by omega)]
    rfl

end Paper7.CircuitLanguages.Relativized.WitnessSearch
#print axioms Paper7.CircuitLanguages.Relativized.WitnessSearch.records


