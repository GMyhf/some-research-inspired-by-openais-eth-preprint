import Paper7.RegionDeploymentCursor
import Paper7.NativeBinaryPaddedCodec
/-! A proof index for the actual carries of the interface counter.
The simulated machine receives neither the index nor a prefix-sum table. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment
open NativeDfsControl.Files NativeDfsLeaf
namespace Source
def region (x:Source) (v:ℕ):Region:=x.rows[v]?.getD fallback
def entries (x:Source) (v:ℕ):ℕ:=2^(x.region v).ports
def offset (x:Source):ℕ→ℕ
  | 0=>0
  | i+1=>x.offset i+x.entries i
def total (x:Source):ℕ:=x.offset x.rows.length

theorem strict_offset (x:Source):StrictMono x.offset:=by
  apply strictMono_nat_of_lt_succ;intro i
  change x.offset i<x.offset i+2^(x.region i).ports;exact Nat.lt_add_of_pos_right (Nat.two_pow_pos _)

theorem offset_le (x:Source) (i:ℕ):i≤x.offset i:=by
  induction i with
  | zero=>exact Nat.zero_le _
  | succ i ih=>exact (Nat.succ_le_succ ih).trans (x.strict_offset (Nat.lt_succ_self _))

theorem locates (x:Source) (j:ℕ):∃v,j<x.offset (v+1):=⟨j,(Nat.lt_succ_self _).trans_le (x.offset_le _)⟩
def vertex (x:Source) (j:ℕ):ℕ:=Nat.find (x.locates j)
def cursor (x:Source) (j:ℕ):ℕ:=j-x.offset (x.vertex j)

theorem between (x:Source) (j:ℕ):x.offset (x.vertex j)≤j ∧ j<x.offset (x.vertex j+1):=by
  refine ⟨?_,Nat.find_spec (x.locates j)⟩
  generalize hv:x.vertex j=v
  cases v with
  | zero=>exact Nat.zero_le _
  | succ i=>
    have h:i<Nat.find (x.locates j):=by change i<x.vertex j;omega
    exact Nat.le_of_not_gt (Nat.find_min (x.locates j) h)

theorem locate (x:Source) {j v:ℕ} (low:x.offset v≤j) (high:j<x.offset (v+1)):x.vertex j=v:=by
  have both:=x.between j
  by_contra neq
  rcases lt_or_gt_of_ne neq with lt|gt
  · have h:=x.strict_offset.monotone (show x.vertex j+1≤v from lt);omega
  · have h:=x.strict_offset.monotone (show v+1≤x.vertex j from gt);omega

theorem position (x:Source) (j:ℕ):x.offset (x.vertex j)+x.cursor j=j ∧ x.cursor j<x.entries (x.vertex j):=by
  have b:=x.between j
  change _≤j ∧ j<x.offset (x.vertex j)+x.entries (x.vertex j) at b
  unfold cursor;omega

theorem current_live (x:Source) {j:ℕ} (ok:j<x.total):x.vertex j<x.rows.length:=by
  by_contra! not_;have m:=x.strict_offset.monotone not_;have s:=(x.between j).1
  change j<x.offset x.rows.length at ok;omega

theorem same_next (x:Source) {j:ℕ} (more:x.cursor j+1<x.entries (x.vertex j)):
    x.vertex (j+1)=x.vertex j ∧ x.cursor (j+1)=x.cursor j+1:=by
  have old:=(x.position j).1
  have vertex_:x.vertex (j+1)=x.vertex j:=x.locate (by omega) (by change j+1<x.offset (x.vertex j)+x.entries (x.vertex j);omega)
  refine ⟨vertex_,?_⟩;unfold cursor;rw [vertex_];omega

theorem later_next (x:Source) {j:ℕ} (last:x.cursor j+1=x.entries (x.vertex j)):
    x.vertex (j+1)=x.vertex j+1 ∧ x.cursor (j+1)=0:=by
  have t:=x.position j
  have eq:j+1=x.offset (x.vertex j+1):=by change _=x.offset (x.vertex j)+x.entries (x.vertex j);omega
  have v:x.vertex (j+1)=x.vertex j+1:=x.locate eq.ge (eq ▸ x.strict_offset (Nat.lt_succ_self _))
  exact ⟨v,by rw [cursor,v,←eq,Nat.sub_self]⟩

theorem all_count (x:Source):x.rows.length≤x.limit:=by
  rcases x with ⟨data,rows⟩;cases rows with
  | nil=>exact Nat.zero_le _
  | cons a xs=>exact ((Source.mk data (a::xs)).extent a (List.mem_cons_self ..)).2.1

theorem port_limit (x:Source) (i:ℕ):(x.region i).ports≤x.limit:=by
  by_cases hi:i<x.rows.length
  · have h:x.region i=x.rows[i]:=by simp [region,hi]
    rw [h];exact (row_charge _ 0).trans ((x.extent _ (List.getElem_mem hi)).1)
  · rw [region,List.getElem?_eq_none (Nat.le_of_not_gt hi)];exact Nat.zero_le _

def keyAt (x:Source) (v j:ℕ):Key x.limit:=
  ⟨v%2^x.limit,MaskFile.mask (x.region v).ports j,Nat.mod_lt _ (Nat.two_pow_pos _),by rw [MaskFile.size];exact x.port_limit v⟩

theorem named (x:Source) {v:ℕ} (live:v<x.rows.length) (j:ℕ):(x.keyAt v j).vertex=v:=
  Nat.mod_eq_of_lt (live.trans (x.all_count.trans_lt Nat.lt_two_pow_self))

theorem key_injective (x:Source) {v u j i:ℕ} (vl:v<x.rows.length) (ul:u<x.rows.length) (ji:j<x.entries v) (ii:i<x.entries u)
    (eq:x.keyAt v j=x.keyAt u i):v=u ∧ j=i:=by
  have same:=congrArg Key.vertex eq;rw [x.named vl,x.named ul] at same;subst u
  refine ⟨rfl,?_⟩
  have bits:=congrArg (fun k:Key x.limit=>NativeJetBinaryPower.exponent k.ports.reverse) eq
  change NativeJetBinaryPower.exponent ((BitStream.low _ j []).reverse)=NativeJetBinaryPower.exponent ((BitStream.low _ i []).reverse) at bits
  change j<2^(x.region v).ports at ji;change i<2^(x.region v).ports at ii
  rwa [NativeJetBinaryPower.padded_value,NativeJetBinaryPower.padded_value,Nat.mod_eq_of_lt ji,Nat.mod_eq_of_lt ii] at bits

end Source
end Paper7.RegionHierarchy.Deployment
#print axioms Paper7.RegionHierarchy.Deployment.Source.key_injective
