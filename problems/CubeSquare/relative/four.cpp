// Integer verification on Q4. No graph list is read.
// Only the lower three-face is reduced by its 48 automorphisms.
// Its opposite face and the independent vertical matching are labelled.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <utility>
#include <vector>
using namespace std;
using i64 = int64_t;
using u32 = uint32_t;

struct Verification {
    int id[16][16]{}, edgeNum[8][8]{};
    int lo[12]{}, hi[12]{}, planes[6]{};
    u32 extract[3][4096][32]{};
    vector<i64> y, g;
    vector<int> valid, bottoms;
    int orbit[4096]{};
    vector<vector<int>> join;
    static void ensure(bool test) {
        if (!test) throw runtime_error("inconsistent data or invalid cube geometry");
    }
    void setup() {
        int n=0;
        for (int x=0;x<8;x++) for (int a: {1,2,4}) if (!(x&a)) {
            lo[n]=x; hi[n]=x+a;
            edgeNum[x][x+a]=edgeNum[x+a][x]=n;
            id[x][x+a]=id[x+a][x]=n;
            id[8+x][8+x+a]=id[8+x+a][8+x]=n+12;
            n++;
        }
        for(int x=0;x<8;x++) id[x][x+8]=id[x+8][x]=24+x;
        ensure(n==12);
        int r=0;
        for (int axis:{1,2,4}) for(int b:{0,axis}) {
            int v=0;
            for(int e=0;e<12;e++) if((lo[e]&axis)==b && (hi[e]&axis)==b) v|=1<<e;
            planes[r++]=v;
        }
        for(int m=0;m<4096;m++) {
            bool ok=true;for(int sq:planes) if((m&sq)==sq)ok=false;
            if(!ok)continue;
            valid.push_back(m);
            int best=m;
            array<int,3> order{1,2,4};
            do {
                for(int start=0;start<8;start++) {
                    int f[8];
                    for(int x=0;x<8;x++) f[x]=start^((x&1)?order[0]:0)^((x&2)?order[1]:0)^((x&4)?order[2]:0);
                    int z=0;
                    for(int e=0;e<12;e++) if(m&(1<<e))
                        z|=1<<edgeNum[f[lo[e]]][f[hi[e]]];
                    ensure(y[m]==y[z]); best=min(best,z);
                }
            } while (next_permutation(order.begin(),order.end()));
            orbit[best]++;
        }
        for(int m:valid) if(orbit[m])bottoms.push_back(m);
        ensure(valid.size()==2902 && bottoms.size()==99);
        join.resize(4096);
        for(int m=0;m<4096;m++) for(int s=0;s<256;s++) {
            bool ok=true;
            for(int e=0;e<12;e++) if((m>>e&1) && (s>>lo[e]&1) && (s>>hi[e]&1)) {ok=false;break;}
            if(ok)join[m].push_back(s);
        }
        // For each of the 8 facets and the 24 roots, list the input bits
        // in their intrinsic order, then tabulate the three disjoint pieces.
        int j=0;
        for(int perpendicular:{1,2,4,8}) for(int side:{0,perpendicular}) {
            vector<int> x;
            for(int v=0;v<16;v++) if((v&perpendicular)==side)x.push_back(v);
            vector<int> bits;
            for(int i=0;i<12;i++)bits.push_back(id[x[lo[i]]][x[hi[i]]]);
            record(j++,bits);
        }
        for(int a:{1,2,4,8})for(int b:{1,2,4,8}) if(a<b) {
            for(int x=0;x<16;x++) if(!(x&(a|b))) {
                int cyc[4]={x,x^a,x^a^b,x^b};
                vector<int> bits;
                for(int i=0;i<4;i++)bits.push_back(id[cyc[i]][cyc[(i+1)%4]]);
                for(int k:{1,2,4,8}) if(k!=a && k!=b) {
                    for(int v:cyc)bits.push_back(id[v][v^k]);
                    for(int i=0;i<4;i++)bits.push_back(id[cyc[i]^k][cyc[(i+1)%4]^k]);
                }
                record(j++,bits);
            }
        }
        ensure(j==32);
    }
    void record(int j,const vector<int>& bits) {
        ensure(bits.size()==(j<8 ? 12u : 20u));
        u32 present=0;
        for(int k:bits){ensure((present&(u32(1)<<k))==0);present|=u32(1)<<k;}
        for(int part=0;part<3;part++) for(int x=0;x<(part==2?256:4096);x++) {
            const u32 m=u32(x)<<(part*12);
            u32 result=0;
            for(int k=0;k<int(bits.size());k++)result|=((m>>bits[k])&1u)<<k;
            extract[part][x][j]=result;
        }
    }
    void verify() {
        uint64_t represented=0,checked=0;
        i64 smallest=numeric_limits<i64>::max();
        int best[3]={-1,-1,-1};
        for(int a:bottoms) for(int b:valid) {
            u32 key[32];
            for(int k=0;k<32;k++)key[k]=extract[0][a][k]|extract[1][b][k];
            for(int s:join[a&b]) {
                const auto& tail=extract[2][s];
                i64 sum=0;
                for(int j=0;j<8;j++)sum+=y[key[j]|tail[j]];
                for(int j=8;j<32;j++)sum-=2*g[key[j]|tail[j]];
                if(sum<0) {
                    cerr<<"Negative at "<<a<<" "<<b<<" "<<s<<" score "<<sum<<"\n";
                    throw runtime_error("negative four-cube");
                }
                if(!(a||b||s))ensure(sum==0);
                else if(sum<smallest) {smallest=sum;best[0]=a;best[1]=b;best[2]=s;}
                checked++;represented+=orbit[a];
            }
        }
        ensure(represented==1226436381ull);
        cout<<"PASS. "<<checked<<" explicit triples after reducing only the bottom face, "
            <<represented<<" labelled four-cubes represented.\n"
            <<"Minimum nonempty numerator "<<smallest<<" at "<<best[0]<<", "<<best[1]<<", "<<best[2]<<".\n";
    }
    void run(const char* path) {
        y.resize(4096);g.resize(1u<<20);
        ifstream in(path,ios::binary);
        ensure(bool(in));
        in.read((char*)y.data(),y.size()*sizeof(i64));
        in.read((char*)g.data(),g.size()*sizeof(i64));
        ensure(bool(in)&&in.peek()==EOF);
        // Fewer than 64 terms, counted with their coefficients, each <= 10^16.
        for(auto t:y)ensure(-10000000000000000ll<=t&&t<=10000000000000000ll);
        for(auto t:g)ensure(-10000000000000000ll<=t&&t<=10000000000000000ll);
        setup();verify();
    }
};
int main(int argc,char** argv) {
    if(argc!=2)return 2;
    try {static Verification V;V.run(argv[1]);}
    catch(const exception& e) {cerr<<e.what()<<"\n";return 1;}
    return 0;
}
