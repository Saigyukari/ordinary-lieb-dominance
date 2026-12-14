module
public import OrdinaryLieb.Quartic

/-! Exact checks of the parameter choices in the comparison. -/

@[expose] public section
noncomputable section
namespace OrdinaryLieb.Envelope.Profile
set_option maxHeartbeats 4000000

def line1 : Profile := ⟨13, 0, 0.231, 0.231, 15/13, 0.041, 1.55, 0.186, 0.86, 4/3, 1, 0, 0⟩

theorem checked1 : Checked line1 := by
  apply check (r := 0.20) (F := 0)
  · constructor
    all_goals norm_num [line1]
  · norm_num [trialTest,piece,Bounds.right,slope,A,D,cap,line1,max_def]
  · norm_num [startTest,Bounds.quad,Bounds.right,line1]
  · refine ⟨by norm_num [line1],?_⟩
    right; constructor
    all_goals norm_num [test,Bounds.bernstein,T,T1,T2,T3,T4,L,D,rho,line1,max_def]
  · norm_num [lateTest,Bounds.quad,Bounds.right,k,γ,D,A,line1,max_def]

def line2 : Profile := ⟨14, 0, 0.429, 0.429, 19/14, 0.100, 1.73, 0.222, 0.70, 4/3, 1, 0, 0⟩

theorem checked2 : Checked line2 := by
  apply check (r := 0.314) (F := (line2.f^2/4))
  · constructor
    all_goals norm_num [line2]
  · norm_num [trialTest,piece,Bounds.right,slope,A,D,cap,line2,max_def]
  · norm_num [startTest,Bounds.quad,Bounds.right,line2]
  · refine ⟨by norm_num [line2],?_⟩
    right; constructor
    all_goals norm_num [test,Bounds.bernstein,T,T1,T2,T3,T4,L,D,rho,line2,max_def]
  · norm_num [lateTest,Bounds.quad,Bounds.right,k,γ,D,A,line2,max_def]

def line3 : Profile := ⟨15, 0, 0.60, 0.60, 23/15, 0.160, 1.925, 0.241, 0.55, 4/3, 1, 0, 0⟩

theorem checked3 : Checked line3 := by
  apply check (r := 0.398) (F := (line3.f^2/4))
  · constructor
    all_goals norm_num [line3]
  · norm_num [trialTest,piece,Bounds.right,slope,A,D,cap,line3,max_def]
  · norm_num [startTest,Bounds.quad,Bounds.right,line3]
  · refine ⟨by norm_num [line3],?_⟩
    right; constructor
    all_goals norm_num [test,Bounds.bernstein,T,T1,T2,T3,T4,L,D,rho,line3,max_def]
  · norm_num [lateTest,Bounds.quad,Bounds.right,k,γ,D,A,line3,max_def]

def line4 : Profile := ⟨16, 0, 0.75, 0.75, 27/16, 0.220, 2.40, 0.234, 0.36, 4/3, 1, 0, 0⟩

theorem checked4 : Checked line4 := by
  apply check (r := 0.467) (F := (line4.f^2/4))
  · constructor
    all_goals norm_num [line4]
  · norm_num [trialTest,piece,Bounds.right,slope,A,D,cap,line4,max_def]
  · norm_num [startTest,Bounds.quad,Bounds.right,line4]
  · refine ⟨by norm_num [line4],?_⟩
    right; constructor
    all_goals norm_num [test,Bounds.bernstein,T,T1,T2,T3,T4,L,D,rho,line4,max_def]
  · norm_num [lateTest,Bounds.quad,Bounds.right,k,γ,D,A,line4,max_def]

def line5 : Profile := ⟨17, 0, 0.883, 0.883, 31/17, 0.270, 3.00, 0.230, 0.16, 1.18, 0.52, 0.40, 0.813⟩

theorem checked5 : Checked line5 := by
  apply check (r := 0.519) (F := (line5.f^2/4))
  · constructor
    all_goals norm_num [line5]
    constructor <;> norm_num [L₀,line5,max_def]
  · norm_num [trialTest,piece,Bounds.right,slope,A,D,cap,line5,max_def]
  · norm_num [startTest,Bounds.quad,Bounds.right,line5]
  · refine ⟨by norm_num [line5],?_⟩
    left
    norm_num [test,Bounds.bernstein,T,T1,T2,T3,T4,L,D,rho,line5,max_def]
  · norm_num [lateTest,Bounds.quad,Bounds.right,k,γ,D,A,line5,max_def]

def line6 : Profile := ⟨18, 0, 1, 1, 41/21, 0.320, 3.80, 0.216, 0, 1.18, 0.52, 0.40, 0.813⟩

theorem checked6 : Checked line6 := by
  apply check (r := 0.564) (F := (line6.f^2/4))
  · constructor
    all_goals norm_num [line6]
    constructor <;> norm_num [L₀,line6,max_def]
  · norm_num [trialTest,piece,Bounds.right,slope,A,D,cap,line6,max_def]
  · norm_num [startTest,Bounds.quad,Bounds.right,line6]
  · refine ⟨by norm_num [line6],?_⟩
    left
    norm_num [test,Bounds.bernstein,T,T1,T2,T3,T4,L,D,rho,line6,max_def]
  · norm_num [lateTest,Bounds.quad,Bounds.right,k,γ,D,A,line6,max_def]

def line7 : Profile := ⟨22, 0, 1.25, 1.25, 53/24, 0.430, 6.60, 0.195, 0, 1.18, 0.46, 0.32, 0.803⟩

theorem checked7 : Checked line7 := by
  apply check (r := 0.654) (F := (line7.f^2/4))
  · constructor
    all_goals norm_num [line7]
    constructor <;> norm_num [L₀,line7,max_def]
  · norm_num [trialTest,piece,Bounds.right,slope,A,D,cap,line7,max_def]
  · norm_num [startTest,Bounds.quad,Bounds.right,line7]
  · refine ⟨by norm_num [line7],?_⟩
    left
    norm_num [test,Bounds.bernstein,T,T1,T2,T3,T4,L,D,rho,line7,max_def]
  · norm_num [lateTest,Bounds.quad,Bounds.right,k,γ,D,A,line7,max_def]

def line8 : Profile := ⟨25, 0, 0.15, 1.703, 2.703, 0.175, 17.4, 0.134, 0, 1.18, 0.38, 0.23, 0.785⟩

theorem checked8 : Checked line8 := by
  apply check (r := 0.415) (F := (line8.f^2/4))
  · constructor
    all_goals norm_num [line8]
    constructor <;> norm_num [L₀,line8,max_def]
  · norm_num [trialTest,piece,Bounds.right,slope,A,D,cap,line8,max_def]
  · norm_num [startTest,Bounds.quad,Bounds.right,line8]
  · refine ⟨by norm_num [line8],?_⟩
    left
    norm_num [test,Bounds.bernstein,T,T1,T2,T3,T4,L,D,rho,line8,max_def]
  · norm_num [lateTest,Bounds.quad,Bounds.right,k,γ,D,A,line8,max_def]

def line9 : Profile := ⟨25, 0.15, 0.35, 1.703, 2.703, 0.465, 11.5, 0.197, 0, 1.18, 0.38, 0.23, 0.785⟩

theorem checked9 : Checked line9 := by
  apply check (r := 0.676) (F := (line9.f^2/4))
  · constructor
    all_goals norm_num [line9]
    constructor <;> norm_num [L₀,line9,max_def]
  · norm_num [trialTest,piece,Bounds.right,slope,A,D,cap,line9,max_def]
  · norm_num [startTest,Bounds.quad,Bounds.right,line9]
  · refine ⟨by norm_num [line9],?_⟩
    left
    norm_num [test,Bounds.bernstein,T,T1,T2,T3,T4,L,D,rho,line9,max_def]
  · norm_num [lateTest,Bounds.quad,Bounds.right,k,γ,D,A,line9,max_def]

def line10 : Profile := ⟨25, 0.35, 1.703, 1.703, 2.703, 0.645, 7.60, 0.242, 0, 1.18, 0.38, 0.23, 0.785⟩

theorem checked10 : Checked line10 := by
  apply check (r := 0.801) (F := (line10.f^2/4))
  · constructor
    all_goals norm_num [line10]
    constructor <;> norm_num [L₀,line10,max_def]
  · norm_num [trialTest,piece,Bounds.right,slope,A,D,cap,line10,max_def]
  · norm_num [startTest,Bounds.quad,Bounds.right,line10]
  · refine ⟨by norm_num [line10],?_⟩
    left
    norm_num [test,Bounds.bernstein,T,T1,T2,T3,T4,L,D,rho,line10,max_def]
  · norm_num [lateTest,Bounds.quad,Bounds.right,k,γ,D,A,line10,max_def]

end OrdinaryLieb.Envelope.Profile
