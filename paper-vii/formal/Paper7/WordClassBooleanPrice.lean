import Paper7.WordClassBooleanAdapter
import Paper7.WeightedRawWidth

namespace Paper7.WordClass

open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.Interpreter BitStream

theorem latest_bounded (base : ℕ→ℕ) (cap : ℕ) (originBound : ∀i,base i≤cap)
    (names : Names) (stored : ∀x∈names,x.2≤cap) (j : ℕ) : latest base names j≤cap := by
  induction names with
  | nil => exact originBound j
  | cons y ys ih =>
    rcases y with ⟨d,k⟩
    by_cases h:j=d
    · simpa [latest,h] using stored (d,k) List.mem_cons_self
    · simpa [latest,h] using ih (fun x m=>stored x (List.mem_cons_of_mem _ m))

theorem bounded_rows (base : ℕ→ℕ) (k : ℕ) (ns : Names) (rs : List Row)
    (original : ∀i,base i≤k) (old : ∀x∈ns,x.2≤k) :
    (∀x∈(fromRows base k ns rs).2,x.2≤k+rs.length) ∧
      ∀d∈(fromRows base k ns rs).1,∃r l h,d=truthRow r l h ∧ l≤k+rs.length ∧ h≤k+rs.length := by
  induction rs generalizing ns k with
  | nil => exact ⟨old,fun _ h=>False.elim (List.not_mem_nil h)⟩
  | cons r rs ih =>
    let ns' : Names := (r.dst,k)::ns
    have ok : ∀x∈ns',x.2≤k+1 := by
      intro x h
      rcases List.mem_cons.mp h with eq|mem
      · rw [eq];exact Nat.le_succ _
      · exact (old x mem).step
    obtain ⟨tail,items⟩:=ih (k+1) ns' (fun i=>(original i).step) ok
    have e : k+1+rs.length=k+(r::rs).length := by simp;omega
    refine ⟨fun x mem=>(tail x mem).trans e.le,?_⟩
    intro d member
    rcases List.mem_cons.mp member with eq|rest
    · refine ⟨r,_,_,eq,?_,?_⟩ <;> exact (latest_bounded base k original ns old _).trans (Nat.le_add_right ..)
    · obtain ⟨r,l,h,eq,lb,hb⟩:=items _ rest
      exact ⟨r,l,h,eq,lb.trans e.le,hb.trans e.le⟩

theorem field_list_upper (f : Field A) (xs : List A) (B : ℕ) (size : ∀x∈xs,f.codec.size x≤B) :
    f.list.codec.size xs≤1+xs.length*(B+1) := by
  change listSize f.codec xs≤_
  induction xs with
  | nil => simp [listSize]
  | cons x xs ih =>
    have hx:=size x List.mem_cons_self
    have ht:=ih (fun y hy=>size y (List.mem_cons_of_mem x hy))
    rw [listSize,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem number_upper (i : ℕ) : Field.number.codec.size i≤2*i+3 := by
  change 2*addressWidth (i+1)+1≤_
  have h:=WeightedRaw.Addresses.width_le (i+1)
  omega

theorem truth_size (r : Row) (l h : ℕ) : opField.codec.size (truthRow r l h)≤2*l+2*h+40 := by
  have ll:=number_upper l
  have hh:=number_upper h
  change _+(_+(_+(_+((1+Field.number.codec.size l+1)+(1+Field.number.codec.size h+1)))))≤_
  have one:=number_upper 1
  change Field.number.codec.size 1+(Field.number.codec.size 1+(Field.number.codec.size 1+(9+((1+Field.number.codec.size l+1)+(1+Field.number.codec.size h+1)))))≤_
  omega

theorem raw_adapter_size (n o : ℕ) (rs : List Row) (out : Fin o→ℕ) :
    bytes (adapter n o rs out)≤500*(n+o+rs.length+5)^2 := by
  let k:=inputSlots n o
  let B:=k+rs.length
  let pair:=fromRows (originalName n) k [] rs
  have init : ∀i,originalName n i≤k := by
    intro i; by_cases h:i<n <;> simp [originalName,h,k,inputSlots]; omega
  obtain ⟨final,each⟩:=bounded_rows (originalName n) k [] rs init (by simp)
  have step : ∀d∈pair.1,opField.codec.size d≤4*B+40 := by
    intro d mem
    obtain ⟨r,l,h,rfl,lb,hb⟩:=each d mem
    have t:=truth_size r l h
    dsimp only [B];omega
  let pins:=List.ofFn (fun i=>latest (originalName n) pair.2 (out i))
  have namesFit : ∀j∈pins,Field.number.codec.size j≤2*B+3 := by
    intro j h
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp h
    have l := latest_bounded (originalName n) B (fun i=>(init i).trans (Nat.le_add_right ..)) pair.2 final (out i)
    have num:=number_upper (latest (originalName n) pair.2 (out i))
    omega
  have bodySize:=field_list_upper opField pair.1 _ step
  have pinSize:=field_list_upper Field.number pins _ namesFit
  have inputsFit:∀v∈inputs n o,(Field.bit.pair Field.number).codec.size v≤2*n+4 := by
    intro v hv
    rcases List.mem_append.mp hv with input|pad
    · obtain ⟨i,rfl⟩:=List.mem_ofFn.mp input
      change 1+Field.number.codec.size i.val≤_
      have h:=number_upper i.val
      have h':=i.isLt
      omega
    · have eq : v=(false,0) := (List.mem_replicate.mp pad).2
      rw [eq]
      change 1+Field.number.codec.size 0≤_
      have z:=number_upper 0
      omega
  have blockSize:=field_list_upper (Field.bit.pair Field.number) (inputs n o) _ inputsFit
  have outputSize:=field_list_upper Field.number (List.range o) (2*o+3) (by
    intro j h; have h':=List.mem_range.mp h;have t:=number_upper j;omega)
  have haltSize:=number_upper (n+o)
  rw [file_size]
  change 3+Field.number.codec.size (n+o)+origins.codec.size (inputs n o)+1+2+
      (opField.list.codec.size pair.1+Field.number.list.codec.size pins)+1+1+1+1+
        Field.number.list.codec.size (List.range o)≤_
  change origins.codec.size (inputs n o)≤_ at blockSize
  rw [inputs_length] at blockSize
  rw [List.length_range] at outputSize
  rw [show pins.length=o from List.length_ofFn] at pinSize
  rw [show pair.1.length=rs.length from row_count ..] at bodySize
  dsimp only [B,k,inputSlots] at bodySize pinSize
  nlinarith

end Paper7.WordClass
#print axioms Paper7.WordClass.raw_adapter_size
