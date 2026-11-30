import Paper7.WordMultiTapeCoordinateFile

/-! Execute all passes of the concrete sequential bit store and charge its
complete witness computation, including past-record scans, variable name
copies, active guard reads, and all writes. -/
namespace Paper7.WordSimulation.MultiTape.Rules.Store
open BitStream
variable {X : Type} [DecidableEq X] {m u q k B N T O : ℕ}

def scan (c : Codec X) (s : Book) : List (Rule X)→Book×ℕ
  | []=>(s,1)
  | r::rs=>let a:=post c r s;let b:=scan c a.1 rs;(b.1,a.2+b.2+1)

theorem scan_value (c : Codec X) (s : Book) (rs : List (Rule X)) :
    contents c (scan c s rs).1=pass (contents c s) rs := by
  induction rs generalizing s with | nil=>rfl | cons r rs ih=>simp only [scan,pass,ih,post_value]

omit [DecidableEq X] in
theorem scan_cost (c : Codec X) (s : Book) (rs : List (Rule X)) (A L U : ℕ) (bits : ∀i,(c.bits i).length≤A)
    (limited : Limited s A) (space : s.length+rs.length≤L) (width : ∀r∈rs,r.guards.length≤U) :
    let out:=scan c s rs
    Limited out.1 A ∧ out.1.length≤s.length+rs.length ∧ out.2≤rs.length*(postPrice A L U+1)+1 := by
  induction rs generalizing s with
  | nil=>exact ⟨limited,by simp [scan],by simp [scan]⟩
  | cons r rs ih=>
    have hs : s.length≤L := by simp only [List.length_cons] at space;omega
    obtain ⟨bound,count,clock⟩:=post_cost c s r A L U bits limited hs (width r List.mem_cons_self)
    have lim : (post c r s).1.length+rs.length≤L := by simp only [List.length_cons] at space;omega
    obtain ⟨new,tail,rest⟩:=ih (post c r s).1 bound lim (fun y h=>width y (List.mem_cons_of_mem _ h))
    refine ⟨new,?_,?_⟩
    · simp only [scan,List.length_cons];omega
    · simp only [scan,List.length_cons];rw [Nat.succ_mul rs.length];omega

def repeatScan (c : Codec X) (s : Book) (rs : List (Rule X)) : ℕ→Book×ℕ
  | 0=>(s,0)
  | n+1=>let last:=repeatScan c s rs n;let next:=scan c last.1 rs;(next.1,last.2+next.2+1)

theorem repeat_value (c : Codec X) (s : Book) (rs : List (Rule X)) (n : ℕ) :
    contents c (repeatScan c s rs n).1=rounds (contents c s) rs n := by
  induction n with | zero=>rfl | succ n ih=>simp only [repeatScan,rounds,scan_value,ih]

omit [DecidableEq X] in
theorem repeat_cost (c : Codec X) (s : Book) (rs : List (Rule X)) (A L U n : ℕ) (bits : ∀i,(c.bits i).length≤A)
    (limited : Limited s A) (space : s.length+n*rs.length≤L) (width : ∀r∈rs,r.guards.length≤U) :
    let out:=repeatScan c s rs n
    Limited out.1 A ∧ out.1.length≤s.length+n*rs.length ∧ out.2≤n*(rs.length*(postPrice A L U+1)+2) := by
  induction n with
  | zero=>exact ⟨limited,by simp [repeatScan],by simp [repeatScan]⟩
  | succ n ih=>
    rw [Nat.succ_mul] at space
    obtain ⟨cap,mem,cost⟩:=ih (by omega)
    obtain ⟨later,nmem,new⟩:=scan_cost c (repeatScan c s rs n).1 rs A L U bits cap (by omega) width
    refine ⟨later,?_,?_⟩
    · simp only [repeatScan];rw [Nat.succ_mul];omega
    · simp only [repeatScan];rw [Nat.succ_mul];omega

def load (c : Codec (Var m q k B N T O)) (x : Fin m→Bool) := (List.finRange m).map (fun i=>(c.bits (.input i),x i))

theorem search_list (key : Tape) (s : Book) : (search key s).1=(s.find? (fun r=>r.1=key)).map Prod.snd := by
  induction s with
  | nil=>rfl
  | cons e s ih=>
    obtain ⟨name,b⟩:=e
    by_cases eq : key=name <;> simp [search,compare_value,eq,eq_comm,ih]

theorem load_value (c : Codec (Var m q k B N T O)) (x : Fin m→Bool) :
    contents c (load c x)=seeds x := by
  funext i
  simp only [contents,search_list,load,List.find?_map,Option.map_map,Function.comp_def,(codecs_inj c).eq_iff]
  cases i with
  | input j=>
    simp [seeds,List.find?_eq_some_iff_getElem,List.finRange]
    exact ⟨j.val,j.isLt,rfl,fun i hi eq=>by have bad : i=j.val :=congrArg Fin.val eq;omega⟩
  | _=>simp [seeds]

def witnessBook (M : Machine q k B) (S : Start m u q k B) (T : ℕ) (port : Fin O→Window q k B (windowSize u T)) (x : Fin m→Bool) :=
  let c:=varFormat m q k B (windowSize u T) T O
  repeatScan c (load c x) (program M S T port) (3*T+3)

def witnessWork (m q k B N T O : ℕ) :=
  let n:=3*T+3
  let R:=programCount q k B N T O
  let A:=nameBound m q k B N T O
  n*(R*(postPrice A (m+n*R) (q+k*B+2)+1)+2)

theorem witness_exact (M : Machine q k B) (S : Start m u q k B) (T : ℕ) (port : Fin O→Window q k B (windowSize u T)) (x : Fin m→Bool) :
    let N:=windowSize u T
    let c:=varFormat m q k B N T O
    let out:=witnessBook M S T port x
    (∀j,(search (c.bits j) out.1).1=some (actual M S T port x j)) ∧ out.2≤witnessWork m q k B N T O := by
  let N:=windowSize u T
  let c:=varFormat m q k B N T O
  let s:=load c x
  let rs:=program M S T port
  let A:=nameBound m q k B N T O
  let R:=programCount q k B N T O
  let n:=3*T+3
  have length_ : s.length=m := by simp [s,load]
  have count_ : rs.length=R := program_count .. 
  have bits (i) : (c.bits i).length≤A := (c.bit_length i).le.trans (var_size i)
  have limited : Limited s A := by intro e h;obtain ⟨i,_,rfl⟩:=List.mem_map.mp h;exact bits (.input i)
  have run:=repeat_cost c s rs A (m+n*R) (q+k*B+2) n bits limited (by rw [length_,count_]) (program_guards M S T port)
  constructor
  · intro j
    have eq:=repeat_value c (load c x) rs n
    rw [load_value,generate_witness M S T port x] at eq
    exact congrFun eq j
  · simpa only [witnessBook,witnessWork,count_,c,s,rs,A,R,n,N] using run.2.2

end Paper7.WordSimulation.MultiTape.Rules.Store
#print axioms Paper7.WordSimulation.MultiTape.Rules.Store.witness_exact
