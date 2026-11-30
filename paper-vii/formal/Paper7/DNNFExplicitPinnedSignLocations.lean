import Paper7.DNNFExplicitPinnedBytes

/-! In the canonical byte stream a private sign occupies exactly one
position. Both pieces around it depend only on the other input bits. -/
namespace Paper7.DNNF.Explicit.PinnedFile

def value (s:Fin n→Bool) (j:ℕ):Bool:=if h:j<n then s ⟨j,h⟩ else false
def heading (N:ℕ):=(List.replicate (digits N) true++[false])++
    CircuitEncoding.Code.field (digits N) (N*N)++CircuitEncoding.Code.field (digits N) (bound N)
def unitsAt (B:ℕ) (s:Fin n→Bool) (j:ℕ):=pinBits B j (value s j)
def unitHead (B:ℕ) (s:Fin n→Bool) (j:ℕ):=(List.range j).flatMap (unitsAt B s)
def suffix (N:ℕ) (s:Fin (N*N)→Bool) (j:ℕ):=
  CircuitEncoding.Code.field (digits N) j++
    ((List.range (N*N-(j+1))).flatMap fun t=>unitsAt (digits N) s (j+1+t))++
    (Printed.entries N).flatMap (pairBits N (digits N))
def beforeSign (N:ℕ) (s:Fin (N*N)→Bool) (j:ℕ):=heading N++unitHead (digits N) s j++[true,false]

theorem lines (width n:ℕ) (f:ℕ→List X):
    (List.range n).flatMap (fun x=>(List.range width).flatMap (fun y=>f (x*width+y)))=
    (List.range (n*width)).flatMap f:=by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,ih,Nat.succ_mul,List.range_add,List.flatMap_append,List.flatMap_map]

theorem compact_units (N:ℕ) [NeZero N] (s:Fin (N*N)→Bool):file N s=heading N++
    unitHead (digits N) s (N*N)++(Printed.entries N).flatMap (pairBits N (digits N)):=by
  have eq:eachPoint N (fun x y=>pinBits (digits N) (x*N+y) (s (name N (Printed.vertex N (x,y)))))=
      unitHead (digits N) s (N*N):=by
    rw [unitHead,←lines N N]
    unfold eachPoint;apply List.flatMap_congr;intro x hx;apply List.flatMap_congr;intro y hy
    have sx:=List.mem_range.mp hx;have sy:=List.mem_range.mp hy
    have lt:x*N+y<N*N:=by
      have h:=Nat.mul_le_mul_right N (Nat.succ_le_of_lt sx);rw [Nat.succ_mul] at h;omega
    change pinBits _ _ (s _) = pinBits _ _ (value s _)
    rw [value,dif_pos lt]
    exact congrArg (fun i=>pinBits (digits N) (x*N+y) (s i)) (Fin.ext (name_at N x y sx sy))
  rw [content,eq];simp only [heading,List.append_assoc]

theorem split_at (N:ℕ) [NeZero N] (s:Fin (N*N)→Bool) (i:Fin (N*N)):
    file N s=beforeSign N s i.val++(s i::suffix N s i.val):=by
  let j:=i.val
  have k:j+1+(N*N-(j+1))=N*N:=by have:=i.isLt;dsimp only [j];omega
  have eq:(List.range (N*N))=List.range j++[j]++(List.range (N*N-(j+1))).map ((j+1)+·):=by
    conv_lhs=>rw [←k,List.range_add,List.range_succ]
  have bit:value s j=s i:=dif_pos i.isLt
  rw [compact_units]
  simp only [beforeSign,suffix,unitHead,eq,List.flatMap_append,List.flatMap_cons,List.flatMap_map,
    unitsAt,pinBits,bit,List.append_assoc,List.cons_append,List.nil_append]
  rfl

theorem unit_size (B:ℕ) (s:Fin n→Bool) (j:ℕ):(unitHead B s j).length=j*(B+3):=by
  induction j with
  | zero=>simp [unitHead]
  | succ j ih=>
    rw [unitHead,List.range_succ,List.flatMap_append,List.length_append]
    change (unitHead B s j).length+(([j]:List ℕ).flatMap (unitsAt B s)).length=_
    simp only [ih,List.flatMap_singleton,unitsAt,pinBits,List.length_append,List.length_cons,List.length_nil,
      CircuitEncoding.Code.field_length,Nat.succ_mul];omega

theorem prefix_size (N:ℕ) (s:Fin (N*N)→Bool) (j:ℕ):
    (beforeSign N s j).length=3*digits N+1+j*(digits N+3)+2:=by
  simp only [beforeSign,heading,List.length_append,List.length_cons,List.length_nil,List.length_replicate,
    CircuitEncoding.Code.field_length,unit_size];omega

theorem outside {N:ℕ} (i:Fin (N*N)) (z z':Fin (N*N)→Bool) (same:∀q,q≠i→z q=z' q):
    beforeSign N z i.val=beforeSign N z' i.val ∧ suffix N z i.val=suffix N z' i.val:=by
  have equalAt (b t:ℕ) (ne:t≠i.val):unitsAt b z t=unitsAt b z' t:=by
    unfold unitsAt value
    by_cases h:t<N*N
    · rw [dif_pos h,dif_pos h,same _ (fun e=>ne (congrArg Fin.val e))]
    · rw [dif_neg h,dif_neg h]
  constructor
  · have a:unitHead (digits N) z i.val=unitHead (digits N) z' i.val:=by
      apply List.flatMap_congr;intro x hx;exact equalAt _ _ (Nat.ne_of_lt (List.mem_range.mp hx))
    rw [beforeSign,beforeSign,a]
  · have a:(List.range (N*N-(i.val+1))).flatMap (fun t=>unitsAt (digits N) z (i.val+1+t))=
        (List.range (N*N-(i.val+1))).flatMap (fun t=>unitsAt (digits N) z' (i.val+1+t)):=by
      apply List.flatMap_congr;intro x _;exact equalAt _ _ (by omega)
    rw [suffix,suffix,a]

theorem sign_byte (N:ℕ) [NeZero N] (s:Fin (N*N)→Bool) (i:Fin (N*N)):
    (file N s)[3*digits N+1+i.val*(digits N+3)+2]?=some (s i):=by
  rw [split_at N s i,←prefix_size N s i.val,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self];rfl

end Paper7.DNNF.Explicit.PinnedFile
#print axioms Paper7.DNNF.Explicit.PinnedFile.sign_byte
#print axioms Paper7.DNNF.Explicit.PinnedFile.outside
