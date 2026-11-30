import Paper7.NativePhysicalGraphSheet
import Paper7.NativePhysicalAddressSheet
import Paper7.NativeMomentSource
import Paper7.CircuitEncodingFields

/-! Compact original graph and packet orientation files. A graph edge
is the physical packet/slot pair followed by independent row and
column bits. The packet symbols occupy six bits at each orientation
of each coordinate. No per-group row or column list is given. -/
namespace Paper7.NativePhysicalSlots.File
open NativeBinary CircuitEncoding.Code NativeMoment ModeLabels
variable {a B E:ℕ}

def bitAt (f:Fin n→Bool) (i:ℕ):Bool:=if h:i<n then f ⟨i,h⟩ else false
def edgeIndex (e:Locations a B E) (second:Bool) (i:ℕ):ℕ:=
  if h:i<E then if second then (e ⟨i,h⟩).2.val else (e ⟨i,h⟩).1.val else 0
def edgeRow (e:Locations a B E) (Y X:Fin E→Bool) (i:ℕ):List Bool:=
  field B.size (edgeIndex e false i)++(field a (edgeIndex e true i)++[bitAt Y i,bitAt X i])
def geometry (e:Locations a B E) (Y X:Fin E→Bool):List Bool:=blocks E (edgeRow e Y X)
def edgeWidth (a B:ℕ):ℕ:=B.size+a+2

theorem edge_length (e:Locations a B E) (Y X:Fin E→Bool) (i:ℕ):(edgeRow e Y X i).length=edgeWidth a B:=by
  simp only [edgeRow,edgeWidth,List.length_append,field_length,List.length_cons,List.length_nil];omega

theorem graph_length (e:Locations a B E) (Y X:Fin E→Bool):(geometry e Y X).length=E*edgeWidth a B:=by
  exact blocks_length (edgeWidth a B) E _ (edge_length e Y X)

theorem edge_fields (e:Locations a B E) (Y X:Fin E→Bool) (m:ℤ→Bool) (b:ℕ)
    (known:view m b (geometry e Y X).length=geometry e Y X) (i:Fin E):
    let pos:=b+edgeWidth a B*i.val
    view m pos B.size=field B.size (e i).1.val ∧ view m (pos+B.size) a=field a (e i).2.val ∧
      m (pos+B.size+a:ℕ)=Y i ∧ m (pos+B.size+a+1:ℕ)=X i:=by
  let pos:=b+edgeWidth a B*i.val
  have bytes:=blocks_field (edgeWidth a B) E b i.val _ (edge_length e Y X) m i.isLt
    (by simpa only [←graph_length e Y X] using known)
  change view m pos (edgeWidth a B)=field B.size (edgeIndex e false i.val)++(field a (edgeIndex e true i.val)++[bitAt Y i.val,bitAt X i.val]) at bytes
  simp only [edgeIndex,dif_pos i.isLt,Bool.false_eq_true,if_false,if_true,bitAt] at bytes
  let l:=field B.size (e i).1.val;let r:=field a (e i).2.val;let bits:List Bool:=[Y i,X i]
  have sl:l.length=B.size:=field_length ..;have sr:r.length=a:=field_length ..
  have t:(l++(r++bits)).length=edgeWidth a B:=by simp only [List.length_append,sl,sr,bits,List.length_cons,List.length_nil,edgeWidth];omega
  obtain ⟨left_,right_⟩:=view_split m pos l (r++bits) (t ▸ bytes)
  rw [sl] at left_ right_;obtain ⟨mids,last_⟩:=view_split m (pos+B.size) r bits right_;rw [sr] at mids last_
  have eq:view m (pos+B.size+a) 2=List.ofFn (fun j:Fin 2=>if j=0 then Y i else X i):=by
    apply last_.trans;rw [List.ofFn_succ,List.ofFn_succ,List.ofFn_zero];simp [bits]
  refine ⟨left_,mids,?_,?_⟩
  · simpa using view_field _ _ _ _ eq (0:Fin 2)
  · simpa using view_field _ _ _ _ eq (1:Fin 2)

def wordAt (z:Pairs a B) (i:ℕ):ℕ:=
  if h:i/(2*a)<B then if k:i/2%a<a then (z ⟨i/(2*a),h⟩ (decide (i%2=1)) ⟨i/2%a,k⟩).val else 0 else 0
def words (z:Pairs a B):List Bool:=blocks (B*(2*a)) (fun i=>field 6 (wordAt z i))

theorem word_position (z:Pairs a B) (p:Fin B) (d:Fin a) (t:Bool):
    wordAt z (p.val*(2*a)+2*d.val+t.toNat)=(z p t d).val:=by
  have ap:0<a:=Nat.zero_lt_of_lt d.isLt
  have ds:2*d.val+t.toNat<2*a:=by have:=d.isLt;cases t <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega
  have positive:0<2*a:=by omega
  have pnum:(p.val*(2*a)+(2*d.val+t.toNat))/(2*a)=p.val:=by
    rw [Nat.mul_comm p.val (2*a),Nat.mul_add_div positive,Nat.div_eq_of_lt ds,Nat.add_zero]
  have expanded:p.val*(2*a)+2*d.val+t.toNat=2*(p.val*a+d.val)+t.toNat:=by ring
  have small:t.toNat<2:=by cases t <;>decide
  have dnum:(p.val*(2*a)+2*d.val+t.toNat)/2%a=d.val:=by
    rw [expanded,Nat.mul_add_div (by decide),Nat.div_eq_of_lt small,Nat.add_zero,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt d.isLt]
  have tnum:(p.val*(2*a)+2*d.val+t.toNat)%2=t.toNat:=by rw [expanded,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt small]
  rw [←Nat.add_assoc] at pnum
  unfold wordAt;split
  next h=>split
          next k=>rw [tnum,show decide (t.toNat=1)=t by cases t <;> rfl]
                  congr 2 <;> apply Fin.ext <;> assumption
          next bad=>exact False.elim (bad (by rw [dnum];exact d.isLt))
  next bad=>exact False.elim (bad (by rw [pnum];exact p.isLt))

theorem words_length (z:Pairs a B):(words z).length=B*(2*a)*6:=blocks_length 6 _ _ (fun _=>field_length ..)

theorem symbol_field (z:Pairs a B) (p:Fin B) (d:Fin a) (t:Bool) (m:ℤ→Bool) (b:ℕ)
    (data:view m b (words z).length=words z):
    view m (b+6*(p.val*(2*a)+2*d.val+t.toNat)) 6=field 6 (z p t d).val:=by
  have near:2*d.val+t.toNat<2*a:=by have:=d.isLt;cases t <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega
  have inside:p.val*(2*a)+2*d.val+t.toNat<B*(2*a):=by
    have h:=Nat.mul_le_mul_right (2*a) p.isLt;rw [Nat.succ_mul] at h;omega
  exact (blocks_field 6 _ _ _ _ (fun i=>field_length 6 (wordAt z i)) m inside data).trans (congrArg (field 6) (word_position z p d t))

end Paper7.NativePhysicalSlots.File
#print axioms Paper7.NativePhysicalSlots.File.edge_fields
#print axioms Paper7.NativePhysicalSlots.File.word_position
