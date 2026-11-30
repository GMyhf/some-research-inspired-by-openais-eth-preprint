import Paper7.QuadraticVerifierPhysicalLast
import Paper7.CircuitLanguageFields

namespace Paper7.QuadraticVerifier.RankReduction.Physical.Layout
open CircuitLanguages

def format : Tape.FinalRows→List Bool
  | none=>[false]
  | some (d,rs)=>[true]++Fields.unary d++rs.flatMap (fun r=>true::r)++[false]
def rowWord (m : ℤ→Bool) (n s p d r : ℕ):List Bool:=
  List.ofFn (fun j : Fin (polyCells d)=>m (result n s p d+r*polyCells d+j.val:ℕ))
def wanted (m : ℤ→Bool) (n s p r : ℕ):=m (flags n s p+(r+2):ℕ)
def group (m : ℤ→Bool) (n s p d : ℕ):ℕ→List Bool
  | 0=>[!rejected m n s p]
  | 1=>if rejected m n s p then [] else Fields.unary d
  | r+2=>if rejected m n s p then [] else if r<s then
      if wanted m n s p r then true::rowWord m n s p d r else []
    else if r=s then [false] else []

theorem print_parts {α : Type} (xs : List α) (f : α→Bool) (g : α→List Bool):
    xs.flatMap (fun i=>if f i then true::g i else [])=((xs.filter f).map g).flatMap (fun r=>true::r):=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>cases h:f x <;>simp [h,ih]

theorem block_indices (f : ℕ→List Bool) (s : ℕ):
    (List.range (s+3)).flatMap f=f 0++f 1++(List.range s).flatMap (fun r=>f (r+2))++f (s+2):=by
  have seq_ : List.range (s+3)=[0,1]++(List.range s).map (fun i=>i+2)++[s+2]:=by
    rw [show s+3=(2+s)+1 by omega,List.range_succ,List.range_add]
    simp only [show List.range 2=[0,1] from rfl,Nat.add_comm 2]
  rw [seq_];simp [List.flatMap_map,List.append_assoc]

theorem groups (m : ℤ→Bool) (n s p d : ℕ):(List.range (s+3)).flatMap (group m n s p d)=
    format (if rejected m n s p then none else some (d,readRows m n s p d)):=by
  rw [block_indices]
  cases bad:rejected m n s p with
  | true=>simp [group,bad,format]
  | false=>
    have mid:(List.range s).flatMap (fun r=>group m n s p d (r+2))=(readRows m n s p d).flatMap (fun r=>true::r):=by
      rw [←List.map_coe_finRange s,List.flatMap_map]
      have eq: (List.finRange s).flatMap (fun i=>group m n s p d (i.val+2))=
          (List.finRange s).flatMap (fun i=>if wanted m n s p i.val then true::rowWord m n s p d i.val else []):=by
        apply congrArg ((List.finRange s).flatMap ·);funext i;simp only [group,bad,Bool.false_eq_true,if_false,i.isLt,if_true]
      change (List.finRange s).flatMap (fun i=>group m n s p d (i.val+2))=_
      rw [eq,print_parts];rfl
    rw [mid];simp [group,bad,format,List.append_assoc]

theorem natural_output (m : ℤ→Bool) (n s : ℕ):let p:=actualStage m n s
    (List.range (s+3)).flatMap (group m n s p (n-p))=format (readFile m n s n 0):=by
  have eof:=final_read m n s n 0 (Nat.zero_add _)
  rw [eof];exact groups m n s _ _

theorem group_bound (m : ℤ→Bool) (n s p d r : ℕ) (dim:d≤n):
    (group m n s p d r).length≤polyCells n+2:=by
  have cells:=monotone dim
  have enough:n≤polyCells n:=by unfold polyCells;omega
  cases r with
  | zero=>simp [group]
  | succ r=>
    cases r with
    | zero=>simp only [group];split <;>simp [Fields.unary];omega
    | succ r=>simp only [group];split_ifs <;>simp [rowWord];omega

end Paper7.QuadraticVerifier.RankReduction.Physical.Layout
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Layout.natural_output

